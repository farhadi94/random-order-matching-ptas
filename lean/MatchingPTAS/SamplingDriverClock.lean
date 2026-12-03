import MatchingPTAS.SamplingDriverLoads
import MatchingPTAS.ObservedStage

/-! The input array update equals the random variable in the one-stage
physical-label concentration bound. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LoadTransfer LocalPatterns Concentration
variable {n m : ℕ}

theorem actual_stage_estimate (cfg : Config n) (b : ℕ → Batch n) (i : ℕ) (H J : Finset (Edge n))
    (v : Fin n) (code : Edge n ↪ Fin m) (z : Fin m → Option Bool)
    (simple : (b i).second.Nodup) (reference : (b i).reference = stageReference H code z)
    (candidate : internalEdges (b i).second.toFinset (active (run cfg b i) i) = stageCandidate J code z)
    (locality : ∀ w T, cfg.score w (view T w cfg.radius)=cfg.score w T) :
    let weight (j : NeighborTerm H J v cfg.radius cfg.support) :=
      coeff (cfg.score (opposite j.val.1 v)) j.val.2 /
        ((cfg.referenceRate i)^(tagSupport code j).card*cfg.candidateRate i)
    observedIncrement cfg b v i =
      (cfg.size i:ℝ)*(termSum weight (tagSupport code) (tagCandidate code) z:ℚ) := by
  let weight (j : NeighborTerm H J v cfg.radius cfg.support) :=
    coeff (cfg.score (opposite j.val.1 v)) j.val.2 / ((cfg.referenceRate i)^(tagSupport code j).card*cfg.candidateRate i)
  have hh : (run cfg b (i+1)).total[v.val] = (run cfg b i).total[v.val] + cfg.size i *
      observedNeighborEstimate (stageReference H code z) (stageCandidate J code z) v cfg.radius cfg.support cfg.score (cfg.referenceRate i) (cfg.candidateRate i) := by
    have h := balances_observed cfg i (run cfg b i) (b i) v simple
    rw [reference,candidate] at h
    exact h
  have he := estimate_on_observations H J v cfg.radius cfg.support code z (cfg.referenceRate i) (cfg.candidateRate i) cfg.score locality
  change observedIncrement cfg b v i = (cfg.size i:ℝ)*(termSum weight (tagSupport code) (tagCandidate code) z:ℚ)
  unfold observedIncrement; rw [hh,he]; push_cast; ring

end MatchingPTAS.SamplingDriver
