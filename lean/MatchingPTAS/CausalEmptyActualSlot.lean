import MatchingPTAS.CausalSlotDormancy
import MatchingPTAS.CausalEmptyWindow

/-! Outer groups have no freeze. A numbered price slot is empty after
its sole boundary of installation and before any suffix arrival. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset
open scoped Classical
variable {O I W n cap m D : ℕ} {τ : ℚ}

theorem ProgramRecipe.outer_quiet (a : ProgramRecipe O I W τ) (unit : Record n→ℕ) (o : Fin O)
    (p : Fin (priceSlots W τ)) :
    let j:=slotID o (0 : Fin (I+1)) p
    let c:=a.code (cap:=cap) unit
    c.group j∉(a.schedule.map Prod.fst).filterMap freezer := by
  intro j c
  rw [a.schedule_order,freeze_schedule]
  have pos : 0<priceSlots W τ:=Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have eq : c.group j=ProgramRecipe.first (W:=W) (τ:=τ) o 0:=chronological_groups pos o 0 p
  rw [eq];simp [isTraining,ProgramRecipe.first,groupID,slotID,epoch,Nat.mul_div_left _ pos]

theorem ProgramRecipe.outer_slot_empty (a : ProgramRecipe O I W τ) (unit : Record n→ℕ) (o : Fin O)
    (p : Fin (priceSlots W τ)) (G : GraphInput n) (guard : Frame n a.K cap a.B→Bool)
    (colors : PMF (Vector (Finset (Fin n)) a.B)) (id : Edge n↪Fin m)
    (z : Master n a.K cap a.B m D) (last : Frame n a.K cap a.B) (on : z.2.current=some last)
    (go : z∈(masterLaw (a.code unit) colors guard a.schedule G id D).support) :
    last.boxes[(slotID o (0:Fin (I+1)) p).val].rows=[] := by
  let j:=slotID o (0:Fin (I+1)) p
  let c:=a.code (cap:=cap) unit
  obtain ⟨tab,_,next⟩:=(PMF.mem_support_bind_iff _ _ _).mp go
  obtain ⟨h,hh,run⟩:=(PMF.mem_support_bind_iff _ _ _).mp next
  obtain ⟨s,hs,finish⟩:=(PMF.mem_support_bind_iff _ _ _).mp run
  have first:=dormant_start colors guard j h hh
  have off:=dormant_requests c guard id tab (a.causal_candidates unit) j a.schedule (a.outer_quiet unit o p) (h,G.records) s first hs
  have atEnd:=dormant_eof c guard id tab (a.causal_candidates unit) j s z off finish last on
  change last.boxes[j.val].rows=[];rw [atEnd.2];rfl

theorem ProgramRecipe.unchosen (a : ProgramRecipe O I W τ) (g : Fin a.K) :
    g∉((a.initialPart g).map Prod.fst).filterMap freezer := by
  rintro hx
  obtain ⟨v,hv,eq⟩:=List.mem_filterMap.mp hx
  have earlier:=a.earlier_owner g v hv
  cases v <;> simp [freezer] at eq
  subst g;exact (lt_irrefl _) earlier

theorem empty_at_install (a : ProgramRecipe O I W τ) (unit : Record n→ℕ) (j : Fin a.K)
    (G : GraphInput n) (guard : Frame n a.K cap a.B→Bool) (colors : PMF (Vector (Finset (Fin n)) a.B))
    (id : Edge n↪Fin m) (t u : Fin m→EdgeTicket a.K D) (q : ℚ) (den : ℕ→ℕ) (N : ℕ)
    (h : FullHistory n a.K cap a.B) (s mid out : Position n a.K cap a.B) (f : Frame n a.K cap a.B) :
    let c:=a.code (cap:=cap) unit
    let g:=c.group j
    h∈(tracedStart colors guard).support →
    s∈(physicalRequests c guard D id t (a.initialPart g) (h,G.records)).support →
    mid∈(physicalRequests c guard D id t (trainRequests g q den N) s).support →
    out∈(physicalRequests c guard D id u [(.freeze g N,.boundary)] mid).support →
    out.1.current=some f → f.boxes[j.val].rows=[] := by
  intro c g start early train freeze live
  have prior:=dormant_requests c guard id t (a.causal_candidates unit) j (a.initialPart g) (a.unchosen g)
    (h,G.records) s (dormant_start colors guard j h start) early
  have quiet : g∉((trainRequests g q den N).map Prod.fst).filterMap freezer:=by
    rintro good;obtain ⟨v,hv,eq⟩:=List.mem_filterMap.mp good;rw [train_cold g q den N _ hv] at eq;contradiction
  have pre:=dormant_requests c guard id t (a.causal_candidates unit) j _ quiet s mid prior train
  have edge:=control_witness c guard D id u (.freeze g N) mid out freeze
  have post:=entry_unused c guard _ j mid.1 out.1 (fun v on=>(pre v on).2) edge.2 f live
  rw [post];rfl

end MatchingPTAS.CausalCall
