import MatchingPTAS.SamplingCapacityRead

noncomputable section
namespace MatchingPTAS.CausalCall
open Resources SamplingDriver UnknownLength
variable {n k : ℕ}

def commandModes (p : Fin k→PhaseMode) : List (Op (Window k) (Record n))→Prop
  | []=>True
  | .boundary w::ops=>(∀m,sourceMode w=some m→p (modeGroup w)=m) ∧ commandModes (afterMode p w) ops
  | .arrival w _::ops=>arrivalMode p w ∧ commandModes p ops

theorem read_modes (phase : Fin k→PhaseMode) (w : Option (Window k)) (xs : List (Record n))
    (tail : List (Op (Window k) (Record n))) (allowed : arrivalMode phase w) (rest : commandModes phase tail) :
    commandModes phase (xs.map (.arrival w)++tail) := by
  induction xs with
  | nil=>exact rest
  | cons x _ ih=>exact ⟨allowed,ih⟩

theorem reached_mode (phase : Fin k→PhaseMode) (w : Window k) : arrivalMode (afterMode phase w) (some w) := by
  cases w <;> simp [arrivalMode,afterMode,modeGroup,destMode]

theorem block_modes (before final : Fin k→PhaseMode) (plan : List (Window k×ℕ)) (xs : List (Record n))
    (planOK : ModeRun before (plan.map Prod.fst) final) : commandModes before (blockTrace plan xs) := by
  induction plan generalizing before xs with
  | nil=>simpa only [blockTrace,List.append_nil] using (read_modes before none xs [] trivial trivial)
  | cons x plan ih=>
    obtain ⟨w,k⟩:=x
    cases planOK with
    | cons openW later=>
      exact ⟨openW,read_modes (afterMode before w) (some w) (xs.take k) _ (reached_mode before w) (ih _ (xs.drop k) later)⟩

end MatchingPTAS.CausalCall
