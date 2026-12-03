import MatchingPTAS.SamplingCapacityCalendar

noncomputable section
namespace MatchingPTAS.CausalCall
open Resources UnknownLength OuterCut PriceRound Acquisition Finset
open scoped Classical
variable {W n k m D : ℕ} {τ : ℚ}

theorem program_reference {O I cap : ℕ} (a : ProgramRecipe O I W τ) (unit : Record n→ℕ)
    (g : Fin a.K) (h : ℕ) (here : .reference g h∈a.schedule.map Prod.fst) :
    ∃j : Fin a.K,(a.code (cap:=cap) unit).group j=g := by
  rw [a.schedule_order] at here
  obtain ⟨j,_,mem⟩:=List.mem_flatMap.mp here
  have pos:0<priceSlots W τ:=Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold groupWindows at mem
  split at mem
  · contradiction
  · rename_i aligned
    split at mem
    · simp at mem
    · simp only [List.mem_append,List.mem_singleton] at mem
      have seen : Window.reference g h∈trainingWindows j ((a.spec j).stages):=by simpa using mem
      obtain ⟨i,_,m⟩:=List.mem_flatMap.mp seen
      have eq : g=j:=(show g=j ∧ h=i from by simpa using m).1
      subst g
      refine ⟨j,Fin.ext ?_⟩
      change j.val/(priceSlots W τ)*(priceSlots W τ)=j.val
      have e:=Nat.mod_add_div j.val (priceSlots W τ)
      simp only [not_not] at aligned
      rw [aligned,Nat.zero_add,Nat.mul_comm] at e;exact e

theorem TuningInput.certified_ops (t : TuningInput W τ) (I n r : ℕ) (small:r≤n) (G : GraphInput n)
    (unit : Record n→ℕ) (id : Edge n↪Fin m) (w : Edge n→ℕ) :
    let a:=t.program I n scoreDen
    let cap:=t.capacity I n
    let c:=a.code (cap:=cap) unit
    ∀(z : Master n a.K cap a.B m D) (init out : FullHistory n a.K cap a.B)
    (χ : Vector (Finset (Fin n)) a.B) (ops : List (Op (Window a.K) (Record n))) (cut:ℕ),
    init.reverseEvents=[] → init.current=some (emptyFrame χ) →
    (ops.filterMap controlOf).IsPrefix (a.schedule.map Prod.fst) →
    (∀g N,Op.boundary (.freeze g N)∈ops→∀j : Fin a.K,c.group j=g→ j.val<cut) →
    (∀j:Fin a.K,j.val<cut→z∉t.priceFault I n cap m D G id w unit r j) →
    (∀x∈offeredRows ops,x∈G.records) → (offeredRows ops).Nodup →
    commandModes (readyModes a.K) ops →
    (∃es,z.2.reverseEvents.reverse=out.reverseEvents.reverse++es) →
    out∈(ticketOps c shapeGuard D id z.1 ops init).support →
    ∃f,out.current=some f ∧ GuardStore G c id z.1 (t.slotLimit I r) (G.records\(offeredRows ops).toFinset) f := by
  intro a cap c z init out χ ops cut clean beginOn calendar past good source once modes later can
  have earlier:=a.causal_candidates (cap:=cap) unit
  have order (j:Fin a.K) : (c.group j).val≤j.val:=Nat.div_mul_le_self _ _
  have reports : priorClaim G c id z (t.slotLimit I r) init ops:=by
    intro pre g N tail eq before after old step future s f start finish
    obtain ⟨off,mark,members⟩:=t.freeze_info I n cap unit ops pre tail g N calendar eq
    have cold:=inactive_prefix c id z.1 init before χ s beginOn start earlier g pre off old
    refine ⟨fun j hj=>(cold j hj).1,?_⟩
    intro h L same j group
    cases same
    have go : g.val≤j.val:=group ▸ order j
    refine ⟨(cold j go).2,?_⟩
    obtain ⟨o,i,p,idx,stage⟩:=members j group
    obtain ⟨left,right,spl,first,unique⟩:=mark
    have limit : t.slotLimit I r j=(t.innerAt I o i).archive*r:=by
      rw [idx,ProgramRecipe.assigned_eq,t.limit_at];simp
    have spent:=good j (past g N (eq ▸ List.mem_append_right _ List.mem_cons_self) j group)
    rw [idx,t.price_fault_at,←idx,group,←stage,←limit] at spent
    rw [spl] at old ⊢
    exact reached_receipt G c shapeGuard id z g j N (a.recipes j) w r _ _ init before after left right first unique clean old step future s f start finish spent
  have refs (g h) (here:Op.boundary (.reference g h)∈ops):=program_reference (cap:=cap) a unit g h (calendar.subset (boundary_control.mpr here))
  have sparse : ReferenceFits G c (t.slotLimit I r):=by
    intro f vote U bank bounded j
    exact t.incoming_fits I n r cap small G f.boxes vote U (bank.slot_input vote) bounded j
  exact guarded_storage G c id z.1 (t.slotLimit I r) G.records init out (emptyFrame χ) ops (readyModes a.K)
    earlier (fun _ _ _=>rfl) order refs (t.slot_limit_fits I n r small) sparse source once beginOn
    (live_initial c χ) (initial_store G c id z.1 (t.slotLimit I r) χ (earlier χ)) modes (past_certifies G c id z _ init out ops later reports) can

end MatchingPTAS.CausalCall
