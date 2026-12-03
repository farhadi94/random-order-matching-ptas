import MatchingPTAS.CausalAvailablePast
import MatchingPTAS.CausalVoteCoordinate

/-! At the first freeze of a slot, its physical permanent box is empty.
The zero vote before training is derived from the actual candidate code. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
open scoped Classical
variable {n k cap b m D : ℕ}

def unusedBox (j : Fin k) (h : FullHistory n k cap b) :=
  ∀s,h.current=some s → s.boxes[j.val]=Box.live [] (by simp)

private theorem boundary_same (c : CopyCode n k cap b) (w : Window k) (s t : Frame n k cap b)
    (can : t∈(enterWindow c w s).support) : t.colors=s.colors ∧ t.boxes=s.boxes := by
  cases w with
  | mark g | reference g i=>
    obtain ⟨_,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp can
    exact ⟨rfl,rfl⟩
  | candidates g i | degrees g i | close g i | freeze g i=>
    simp only [enterWindow,PMF.mem_support_pure_iff] at can
    subst t;exact ⟨rfl,rfl⟩

theorem entry_unused (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (w : Window k)
    (j : Fin k) (h out : FullHistory n k cap b) (unused : unusedBox j h)
    (yes : out∈(tracedOp c ok (.boundary w) h).support) : unusedBox j out := by
  intro last live
  have proj : out.current∈(opStep (copyProgram c (PMF.pure h.colors) ok) (.boundary w) h.current).support:=by
    rw [←traced_op_project];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨out,yes,rfl⟩
  rw [live] at proj
  cases old : h.current with
  | none=>simp [old,opStep,copyProgram] at proj
  | some s=>
    rw [old] at proj
    obtain ⟨v,step,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp proj
    by_cases pass : ok v <;> simp [pass] at eq
    subst v;rw [(boundary_same c w s last step).2,unused s old]

theorem dormant_empty (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (id : Edge n↪Fin m)
    (tab : Fin m→EdgeTicket k D) (ops : List (Op (Window k) (Record n))) (j : Fin k)
    (causal : ∀χ,readsEarlier (c.candidate χ)) (cold : ∀op∈ops,noLaterActivation c j.val op)
    (h out : FullHistory n k cap b) (off : blank j.val h) (unused : unusedBox j h)
    (take : out∈(fixedOps (tracedOp c ok) (ticketArrival c ok D) tab (ops.map (keyOp id)) h).support) : unusedBox j out := by
  induction ops generalizing h with
  | nil=>simp [fixedOps] at take;subst out;exact unused
  | cons op ops ih=>
    have clean (o) (inTail : o∈ops):=cold o (List.mem_cons_of_mem _ inTail)
    have one (o) (inOne : o∈[op]):noLaterActivation c j.val o:=by
      simp at inOne;subst o;exact cold op List.mem_cons_self
    let next : PMF (FullHistory n k cap b):=match op with
      | .boundary w=>tracedOp c ok (.boundary w) h
      | .arrival w x=>ticketArrival c ok D (.arrival w x) h (tab (id x.edge))
    have step : out∈(next.bind (fixedOps (tracedOp c ok) (ticketArrival c ok D) tab (ops.map (keyOp id)))).support:=by
      cases op <;> exact take
    obtain ⟨mid,hmid,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp step
    have legal : mid∈(fixedOps (tracedOp c ok) (ticketArrival c ok D) tab ([op].map (keyOp id)) h).support:=by
      cases op <;> simpa [next,keyOp,fixedOps,PMF.bind_pure] using hmid
    apply ih clean mid (before_activation c ok D j.val id tab [op] one h mid off legal) _ tail
    cases op with
    | boundary w=>exact entry_unused c ok w j h mid unused hmid
    | arrival w x=>
      intro last live
      cases old : h.current with
      | none=>simp [next,ticketArrival,old] at hmid;subst mid;contradiction
      | some s=>
        let bits:=promisedVotes c s D id tab x
        let f:=applyPhysical c w s bits x
        have eq : mid=recordEvent h (.arrival w x) [] (some bits) (if ok f then some f else none):=
          by simpa only [next,ticketArrival,old,PMF.mem_support_pure_iff,bits,promisedVotes,f] using hmid
        subst mid
        change (if ok f then some f else none)=some last at live
        by_cases pass : ok f <;> simp [pass] at live
        subst last
        have zero : bits[j.val]=false:=by
          rw [show bits[j.val]=_ from vote_coordinate (c.candidate s.colors) (causal s.colors) s.policies x _ j,
              off s old j le_rfl];rfl
        simp only [f,physical_boxes,saveVotes,Vector.getElem_ofFn,zero,Bool.false_eq_true,if_false,unused s old]

end MatchingPTAS.CausalCall
