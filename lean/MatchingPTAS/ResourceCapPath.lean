import MatchingPTAS.ResourceModeCalendar

/-! # From two actual storage capacities to a structurally surviving execution -/
namespace MatchingPTAS.Resources
variable {n k cap b : ℕ}

def boundaries : List (Op (Window k) (Record n))→List (Window k)
  | []=>[]
  | .boundary w::ops=>w::boundaries ops
  | .arrival ..::ops=>boundaries ops

inductive FitsTrace (code : CopyCode n k cap b) :
    Frame n k cap b→List (Op (Window k) (Record n))→Frame n k cap b→Prop
  | nil (s) : FitsTrace code s [] s
  | boundary {s m t w ops} (step : m∈(enterWindow code w s).support) (room : replayRoom code s w m)
      (tail : FitsTrace code m ops t) : FitsTrace code s (.boundary w::ops) t
  | arrival {s t window r ops} (votes : Vector Bool k)
      (permanent : ∀j : Fin k,votes[j.val]=true → s.boxes[j.val].rows.length<cap)
      (scratch : referenceRoom code s window votes r)
      (tail : FitsTrace code (applyPhysical code window s votes r) ops t) :
      FitsTrace code s (.arrival window r::ops) t

/-- Deterministic across all histories of the physical votes and replay
samples. It applies at a partial window and to any prefix of a fitting run. -/
theorem real_caps_live (code : CopyCode n k cap b) {s t : Frame n k cap b}
    {ops : List (Op (Window k) (Record n))} (fits : FitsTrace code s ops t)
    {before final : Fin k→PhaseMode} (calendar : ModeRun before (boundaries ops) final)
    (start : ValidModes code s before) : ValidModes code t final := by
  induction fits generalizing before final with
  | nil x=>cases calendar;exact start
  | boundary step room tail ih=>
    cases calendar with
    | cons pre rest=>exact ih rest (live_entry code _ _ _ before start pre step room)
  | arrival votes permanent scratch tail ih=>
    exact ih calendar (live_physical code _ _ votes _ before start permanent scratch)

theorem live_initial (code : CopyCode n k cap b) (c : Vector (Finset (Fin n)) b) :
    ValidModes code (emptyFrame c) (readyModes k) := by
  intro j
  simp [emptyFrame,modeOf,readyModes,isStopped]

/-- The boundary projection ignores every physical record, independent of
quotas or of an empty stream. -/
theorem block_boundary (plan : List (Window k×ℕ)) (records : List (Record n)) :
    boundaries (blockTrace plan records)=plan.map Prod.fst := by
  have app (xs : List (Op (Window k) (Record n))) (ys : List (Op (Window k) (Record n))) :
      boundaries (xs++ys)=boundaries xs++boundaries ys := by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>cases x <;> simp [boundaries,ih]
  have absent (xs : List (Record n)) (w : Option (Window k)) : boundaries (xs.map (.arrival w))=[] := by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>simpa only [List.map_cons,boundaries] using ih
  induction plan generalizing records with
  | nil=>exact absent records none
  | cons a xs ih=>
    obtain ⟨w,len⟩:=a
    change w::boundaries ((records.take len).map (.arrival (some w)) ++ blockTrace xs (records.drop len))=_
    simp only [app,absent,ih,List.nil_append,List.map_cons]

end MatchingPTAS.Resources
