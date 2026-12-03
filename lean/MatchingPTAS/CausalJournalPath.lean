import MatchingPTAS.CausalMasterSuffix

/-! The support of a chronological computation determines exact journal
slices, their original admissions, and both bounding frames. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset
open scoped Classical
variable {n k cap b m D : ℕ}

inductive FrameChain : Option (Frame n k cap b)→List (PhysicalEvent n k cap b)→Option (Frame n k cap b)→Prop
  | nil (f) : FrameChain f [] f
  | step {f last e es} : e.before=f → FrameChain e.afterFrame es last→FrameChain f (e::es) last

structure Slice (h out : FullHistory n k cap b) (ops : List (Op (Window k) (Record n))) where
  rows : List (PhysicalEvent n k cap b)
  journal : out.reverseEvents.reverse=h.reverseEvents.reverse++rows
  steps : rows.map PhysicalEvent.step=ops
  chain : FrameChain h.current rows out.current

theorem boundary_event (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (w : Window k)
    (h v : FullHistory n k cap b) (reached : v∈(tracedOp c guard (.boundary w) h).support) :
    ∃e,v.reverseEvents=e::h.reverseEvents ∧ e.step=.boundary w ∧ e.before=h.current ∧ e.afterFrame=v.current := by
  cases eq : h.current with
  | none=>
    simp [tracedOp,eq] at reached
    subst v;exact ⟨_,rfl,rfl,eq,rfl⟩
  | some f=>
    simp only [tracedOp,eq] at reached
    obtain ⟨q,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp reached
    exact ⟨_,rfl,rfl,eq,rfl⟩

theorem ticket_event (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (w : Option (Window k)) (x : Record n) (row : EdgeTicket k D)
    (h v : FullHistory n k cap b) (go : v∈(ticketArrival c guard D (.arrival w x) h row).support) :
    ∃e,v.reverseEvents=e::h.reverseEvents ∧ e.step=.arrival w x ∧ e.before=h.current ∧ e.afterFrame=v.current := by
  cases eq : h.current <;> simp only [ticketArrival,eq,PMF.mem_support_pure_iff] at go <;> subst v <;> exact ⟨_,rfl,rfl,eq,rfl⟩

theorem execution_slice (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (id : Edge n↪Fin m)
    (t : Fin m→EdgeTicket k D) (ops : List (Op (Window k) (Record n))) (h out : FullHistory n k cap b)
    (can : out∈(fixedOps (tracedOp c guard) (ticketArrival c guard D) t (ops.map (keyOp id)) h).support) :
    Nonempty (Slice h out ops) := by
  induction ops generalizing h with
  | nil=>simp [fixedOps] at can;subst out;exact ⟨⟨[],by simp,rfl,.nil _⟩⟩
  | cons op ops ih=>
    have go (f : FullHistory n k cap b) (e : PhysicalEvent n k cap b)
        (tag : f.reverseEvents=e::h.reverseEvents) (kind : e.step=op) (bef : e.before=h.current)
        (aft : e.afterFrame=f.current) (rest : Nonempty (Slice f out ops)) : Nonempty (Slice h out (op::ops)):=by
      obtain ⟨s⟩:=rest
      refine ⟨⟨e::s.rows,?_,by simp [kind,s.steps],.step bef (aft.symm ▸ s.chain)⟩⟩
      rw [s.journal,tag,List.reverse_cons,List.append_assoc,List.singleton_append]
    cases op with
    | boundary w=>
      obtain ⟨f,step,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
      obtain ⟨e,h1,h2,h3,h4⟩:=boundary_event c guard w h f step
      exact go f e h1 h2 h3 h4 (ih f tail)
    | arrival w x=>
      obtain ⟨f,step,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
      obtain ⟨e,h1,h2,h3,h4⟩:=ticket_event c guard D w x _ h f step
      exact go f e h1 h2 h3 h4 (ih f tail)

theorem slice_records (h out : FullHistory n k cap b) (ops : List (Op (Window k) (Record n))) (s : Slice h out ops) :
    s.rows.flatMap eventRows=offeredRows ops := by
  have all (l : List (PhysicalEvent n k cap b)) : l.flatMap eventRows=offeredRows (l.map PhysicalEvent.step):=by
    induction l with
    | nil=>rfl
    | cons e es ih=>cases e with
      | mk step hits votes f g=>cases step <;> simp [eventRows,offeredRows,ih]
  exact (all s.rows).trans (congrArg offeredRows s.steps)

end MatchingPTAS.CausalCall
