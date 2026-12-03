import MatchingPTAS.CausalTraceSamples
import MatchingPTAS.SamplingPhysicalOrder
import MatchingPTAS.CausalSlotJournal

/-! Recover the exact physical vote journal inside the same full trace
that contains the training intervals. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength SamplingDriver Acquisition Sampling
open scoped Classical
variable {n k cap b : ℕ}

def eventVote (ev : PhysicalEvent n k cap b) : Option (VoteRecord n k) :=
  match ev.step,ev.votes with | .arrival _ x,some z=>some (z,x) | _,_=>none

def fullJournal (h : FullHistory n k cap b) : Journal n k cap b :=
  (h.current,h.reverseEvents.filterMap eventVote)

theorem logged_step (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (op : Op (Window k) (Record n)) (h : FullHistory n k cap b) :
    (tracedOp c guard op h).map fullJournal=journalStep c colors guard op (fullJournal h) := by
  cases was : h.current with
  | none=>cases op <;> simp [tracedOp,was,fullJournal,journalStep,copyProgram,recordEvent,eventVote,PMF.pure_map] <;> rfl
  | some f=>
    cases op with
    | arrival a x=>
      simp only [tracedOp,was,fullJournal,journalStep,PMF.map_comp]
      rfl
    | boundary j=>
      simp only [tracedOp,was,fullJournal,journalStep,copyProgram,PMF.map_comp]
      rw [←traced_entry_project c j f,PMF.map_comp]
      rfl

theorem logged_ops (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (q : PMF (FullHistory n k cap b)) (ops : List (Op (Window k) (Record n))) :
    (tracedOps c guard q ops).map fullJournal=journalOps c colors guard (q.map fullJournal) ops := by
  induction ops generalizing q with
  | nil=>rfl
  | cons op ops ih=>
    rw [tracedOps,ih,journalOps,PMF.map_bind]
    simp_rw [logged_step c colors]
    rw [PMF.bind_map];rfl

theorem full_boxes (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (ops : List (Op (Window k) (Record n))) (h : FullHistory n k cap b)
    (possible : h∈(tracedOps c guard (tracedStart colors guard) ops).support) : BoxesCorrect (fullJournal h) := by
  have start : (tracedStart colors guard).map fullJournal=journalStart c colors guard := by
    unfold tracedStart journalStart
    simp only [copyProgram,PMF.map_comp];rfl
  have member : fullJournal h∈((tracedOps c guard (tracedStart colors guard) ops).map fullJournal).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨h,possible,rfl⟩
  rw [logged_ops c colors,start] at member
  exact (actual_journal c colors guard ops).2 _ member

theorem full_slot_archive (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (ops : List (Op (Window k) (Record n))) (h : FullHistory n k cap b)
    (possible : h∈(tracedOps c guard (tracedStart colors guard) ops).support)
    (f : Frame n k cap b) (live : h.current=some f) (j : Fin k) (xs : List (Record n)) (bits : Edge n→Bool)
    (once : (xs.map Record.edge).Nodup) (late : yesRows j (fullJournal h).2=xs.filter (fun x=>bits x.edge)) :
    edgeSet f.boxes[j.val].rows.toFinset=archiveFromStream (cap+1) bits (xs.map Record.edge) :=
  journal_slot_return _ (full_boxes c colors guard ops h possible) f live j xs bits once late

end MatchingPTAS.CausalCall
