import MatchingPTAS.ResourceProvenance

/-! # Compact physical state from the provenance invariant -/
namespace MatchingPTAS.Resources
variable {n k cap b B w : ℕ}

theorem arrival_physical_bound (code : CopyCode n k cap b) (z : Option (Window k)) (s : Frame n k cap b)
    (old : PhysicalBound B s) (votes : Vector Bool k) (r : Record n) (input : recordBound B r) :
    PhysicalBound B (applyPhysical code z s votes r) := by
  exact arrival_rows code z s old votes r input

theorem entry_physical_bound (code : CopyCode n k cap b) (z : Window k) (s : Frame n k cap b)
    (old : PhysicalBound B s) : Supported (PhysicalBound B) (enterWindow code z s) := by
  exact entry_rows code z s old

def GoodFrame (B w : ℕ) (s : Option (Frame n k cap b)) : Prop :=
  match s with | none=>True | some f=>frameGuard w f=true ∧ PhysicalBound B f

/-- On any original stream of records of precision B, every reachable live
payload has a lossless fixed-width representation. The test guard never
needs to know B; only the original physical record lists depend on it. -/
theorem reached_layout (code : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (law : PMF (List (Window k×ℕ))) (xs : List (Record n)) (hp : ∀x∈xs,recordBound B x) :
    let M:=knownCopy code colors (frameGuard w) law
    ∀st∈(M.read M.start xs).support,
      (∀f,st.2=some f→Compactable B w f) ∧ ∃plan∈law.support,st.1=clockAt plan xs.length := by
  intro M st hs
  obtain ⟨live,route⟩ := reached_rows (frameGuard w) code colors law xs hp st hs
  refine ⟨?_,route⟩
  intro f hf
  obtain ⟨ok,p⟩ := live f hf
  exact guard_layout f ok p

end MatchingPTAS.Resources
