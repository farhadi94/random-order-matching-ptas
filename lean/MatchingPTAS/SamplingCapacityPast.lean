import MatchingPTAS.SamplingCapacityJournal
import MatchingPTAS.CausalUnusedBox

noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength
open scoped Classical
variable {n k cap b m D : ℕ}

def priorClaim (G : GraphInput n) (c : CopyCode n k cap b) (id : Edge n↪Fin m) (z : Master n k cap b m D)
    (limit : Fin k→ℕ) (init : FullHistory n k cap b) (ops : List (Op (Window k) (Record n))) : Prop :=
  ∀pre g N tail,ops=pre++(.boundary (.freeze g N)::tail) →
  ∀before after : FullHistory n k cap b,before∈(ticketOps c shapeGuard D id z.1 pre init).support →
  after∈(tracedOp c shapeGuard (.boundary (.freeze g N)) before).support →
  (∃later,z.2.reverseEvents.reverse=after.reverseEvents.reverse++later) →
  liveBirth c id z.1 limit (G.records\(offeredRows pre).toFinset) before after (.boundary (.freeze g N))

theorem past_certifies (G : GraphInput n) (c : CopyCode n k cap b) (id : Edge n↪Fin m)
    (z : Master n k cap b m D) (limit : Fin k→ℕ) (init out : FullHistory n k cap b)
    (ops : List (Op (Window k) (Record n))) (later : ∃es,z.2.reverseEvents.reverse=out.reverseEvents.reverse++es)
    (claims : priorClaim G c id z limit init ops) :
    attainedBirths c id z.1 limit G.records init out ops := by
  have walk (tail : List (Op (Window k) (Record n))) (pre : List (Op (Window k) (Record n)))
      (h : FullHistory n k cap b) (split : ops=pre++tail)
      (before : h∈(ticketOps c shapeGuard D id z.1 pre init).support) :
      attainedBirths c id z.1 limit (G.records\(offeredRows pre).toFinset) h out tail := by
    induction tail generalizing pre h with
    | nil=>trivial
    | cons op tail ih=>
      intro next step more
      have joined : next∈(ticketOps c shapeGuard D id z.1 (pre++[op]) init).support:=by
        rw [ops_append];exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨h,before,step⟩
      have eq : ops=(pre++[op])++tail:=by simpa [List.append_assoc] using split
      have rest:=ih (pre++[op]) next eq joined
      have unread : unreadStep (G.records\(offeredRows pre).toFinset) op=G.records\(offeredRows (pre++[op])).toFinset:=by
        cases op with
        | boundary w=>simp [unreadStep,records_append,offeredRows]
        | arrival w x=>ext y;simp [unreadStep,records_append,offeredRows];tauto
      refine ⟨?_,unread ▸ rest⟩
      cases op with
      | arrival _ _=>trivial
      | boundary w=>cases w with
        | freeze g N=>
          obtain ⟨sl⟩:=execution_slice c shapeGuard id z.1 tail next out more
          obtain ⟨es,ending⟩:=later
          have extend : z.2.reverseEvents.reverse=next.reverseEvents.reverse++(sl.rows++es):=by rw [ending,sl.journal,List.append_assoc]
          apply claims pre g N tail split h next before _ ⟨_,extend⟩
          simpa only [ticketOps,List.map_cons,List.map_nil,keyOp,fixedOps,PMF.bind_pure] using step
        | mark _|reference _ _|candidates _ _|degrees _ _|close _ _=>trivial
  simpa only [offeredRows,List.toFinset_nil,sdiff_empty] using walk ops [] init rfl (by simp [ticketOps,fixedOps])

theorem inactive_prefix (c : CopyCode n k cap b) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (initial h : FullHistory n k cap b) (colors : Vector (Finset (Fin n)) b) (f : Frame n k cap b)
    (start : initial.current=some (emptyFrame colors)) (endOn : h.current=some f)
    (causal : ∀χ,readsEarlier (c.candidate χ)) (g : Fin k) (pre : List (Op (Window k) (Record n)))
    (cold : ∀op∈pre,noLaterActivation c g.val op) (can : h∈(ticketOps c shapeGuard D id tab pre initial).support) :
    ∀j : Fin k,g.val≤j.val→f.policies[j.val]=none ∧ f.boxes[j.val].rows=[] := by
  have idle (p : ℕ) : blank p initial:=by
    intro y a j _;rw [start] at a;cases a;simp [emptyFrame]
  have noRules:=before_activation c shapeGuard D g.val id tab pre cold initial h (idle _) can
  intro j later
  have empty : unusedBox j initial:=by intro y a;rw [start] at a;cases a;simp [emptyFrame]
  have cold' (op) (seen : op∈pre) : noLaterActivation c j.val op:=by
    cases op with
    | boundary w=>exact fun u hu=>cold _ seen u (later.trans hu)
    | arrival _ _=>trivial
  have noRows:=dormant_empty c shapeGuard id tab pre j causal cold' initial h (idle j.val) empty can
  exact ⟨noRules f endOn j later,by rw [noRows f endOn];rfl⟩

end MatchingPTAS.CausalCall
