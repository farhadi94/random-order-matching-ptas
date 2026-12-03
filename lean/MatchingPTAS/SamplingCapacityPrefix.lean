import MatchingPTAS.SamplingCapacityTuned
import MatchingPTAS.CausalPriceVisit

noncomputable section
namespace MatchingPTAS.CausalCall
open Resources UnknownLength OuterCut PriceRound Acquisition Finset PrefixOrders
open scoped Classical
variable {W n k m D : ℕ} {τ : ℚ}

theorem prefix_mode_run {p q : Fin k→PhaseMode} (xs tail : List (Window k)) (run : ModeRun p (xs++tail) q) :
    ∃m,ModeRun p xs m := by
  induction xs generalizing p with
  | nil=>exact ⟨_,.nil _⟩
  | cons w xs ih=>cases run with | cons pre next=> obtain ⟨_,h⟩:=ih next; exact ⟨_,.cons pre h⟩

theorem tape_with_eof_modes (id : Edge n↪Fin m) (cmd : List (Window k×Request)) (U : Finset (Record n)) (p q : Fin k→PhaseMode)
    (mode : ModeRun p (cmd.map Prod.fst) q) (v) (can : v∈(prefixTape id cmd U).support) (xs : List (Record n)) :
    commandModes p (v.1++xs.map (.arrival none)) := by
  induction cmd generalizing U v p with
  | nil=>
    simp [prefixTape] at can;subst v
    simpa using read_modes p none xs [] trivial trivial
  | cons w cmd ih=>
    obtain ⟨w,req⟩:=w
    cases mode with
    | cons before after=>
      obtain ⟨_,_,step⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
      obtain ⟨ys,_,next⟩:=(PMF.mem_support_bind_iff _ _ _).mp step
      obtain ⟨q,ready,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp next
      rw [List.append_assoc]
      exact ⟨before,read_modes (afterMode p w) (some w) ys _ (reached_mode p w) (ih _ _ after _ ready)⟩

theorem TuningInput.certified_request (t : TuningInput W τ) (I n r : ℕ) (small:r≤n) (G : GraphInput n)
    (unit : Record n→ℕ) (id : Edge n↪Fin m) (w : Edge n→ℕ) :
    let a:=t.program I n scoreDen
    let cap:=t.capacity I n
    let c:=a.code (cap:=cap) unit
    ∀(z : Master n a.K cap a.B m D) (init : FullHistory n a.K cap a.B) (out : Position n a.K cap a.B)
    (colors : PMF (Vector (Finset (Fin n)) a.B)) (ss : List (Window a.K×Request)) (cut:ℕ),
    init∈(tracedStart colors shapeGuard).support →
    (ss.map Prod.fst).IsPrefix (a.schedule.map Prod.fst) →
    (∀g N,Window.freeze g N∈ss.map Prod.fst→∀j : Fin a.K,c.group j=g→j.val<cut) →
    (∀j:Fin a.K,j.val<cut→z∉t.priceFault I n cap m D G id w unit r j) →
    (∃es,z.2.reverseEvents.reverse=out.1.reverseEvents.reverse++es) →
    out∈(physicalRequests c shapeGuard D id z.1 ss (init,G.records)).support →
    ∃f,out.1.current=some f ∧ GuardStore G c id z.1 (t.slotLimit I r) out.2 f := by
  intro a cap c z init out colors ss cut ready cal cutoff good later can
  obtain ⟨χ,_,ei⟩:=(PMF.mem_support_map_iff _ _ _).mp ready
  have pass : shapeGuard (emptyFrame (cap:=cap) χ : Frame n a.K cap a.B)=true:=decide_eq_true (modes_shape c _ _ (live_initial c χ))
  have empty : init.current=some (emptyFrame χ):=by rw [←ei];simp [pass]
  rw [physicalRequests,prefix_ops_fixed] at can
  obtain ⟨x,hx,endRun⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
  obtain ⟨u,hu,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp endRun
  have controls:=prefix_controls id ss G.records x hx
  have order:=full_offer_order id ss G.records x hx x.2.toList (mem_orders.mpr (List.Perm.refl _))
  rw [records_append] at order
  have input (e) (he:e∈offeredRows x.1) : e∈G.records:=order_set order ▸ List.mem_toFinset.mpr (List.mem_append_left _ he)
  have phase:ModeRun (readyModes a.K) (a.schedule.map Prod.fst) (readyModes a.K):=mode_calendar ..
  obtain ⟨tail,eq⟩:=cal
  rw [←eq] at phase
  obtain ⟨finalP,pm⟩:=prefix_mode_run _ _ phase
  have eq':(x.1.filterMap controlOf).IsPrefix (a.schedule.map Prod.fst):=controls ▸ ⟨tail,eq⟩
  have t':=t.certified_ops I n r small G unit id w z init u χ x.1 cut (initial_log _ _ _ ready) empty eq'
    (fun g N seen=>cutoff g N (controls ▸ boundary_control.mpr seen)) good input (List.nodup_append.mp (order_nodup order)).1
    (by simpa using tape_with_eof_modes id ss G.records _ _ pm x hx []) later (by simpa only [staticRun,PMF.pure_bind] using hu)
  rw [prefix_unread id ss G.records x hx] at t'
  exact t'

end MatchingPTAS.CausalCall
