import MatchingPTAS.SamplingAcquisition
import MatchingPTAS.SamplingTrainingConfidence

/-! # Acquisition from conditional stage bounds on one common history space -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Sampling Real
variable {n : ℕ}

/-- Combines stage-local conditional risks, separately controlled future-window
or initial-reference events, the physical suffix hash, and the hard graph cap. -/
theorem physical_acquisition_from_stages {Ω H : Type*} [DecidableEq Ω] [DecidableEq H]
    (worlds other : Finset Ω) (nonempty : worlds.Nonempty)
    (cfg : Ω → Config n) (N cap small : ℕ) (fits : small ≤ cap) (d : Ω → Input n) (nonnegative : ∀ ω i, 0 ≤ (cfg ω).size i)
    (J : Ω → Finset (Edge n)) (a : Ω → RankBudget n) (R : Ω → ℕ → Finset (Edge n))
    (s : Ω → SpaceBudget n) (k : ℕ) (hk : 0<k) (owner : Ω → Edge n → Fin k) (cover : Ω → Fin k → Fin n)
    (u loss : ℚ) (hu : 0 ≤ u) (ξ budget : ℝ)
    (bad : ℕ → Finset Ω) (history : ℕ → Ω → H) (eps : ℕ → ℝ) (hε : ∀ i < N, 0 ≤ eps i)
    (extra : (other.card:ℝ) ≤ ξ*worlds.card) (sub : ∀ i < N, bad i ⊆ worlds)
    (adapted : ∀ i < N, ∀ w ∈ worlds, ∀ w' ∈ worlds, history i w=history i w' →
      ∀ j < i, w ∈ bad j ↔ w' ∈ bad j)
    (conditional : ∀ i < N, ∀ w ∈ worlds, (∀ j < i, w ∉ bad j) →
      (((bad i).filter (fun w' => history i w'=history i w)).card:ℝ) ≤
      eps i*((worlds.filter (fun w' => history i w'=history i w)).card:ℝ))
    (good : ∀ ω ∈ worlds, ω ∉ other → (∀ i < N, ω ∉ bad i) →
      (∀ i ≤ N, (d ω).suffix.toFinset ⊆ R ω i) ∧ GoodRank (cfg ω) N (d ω) (R ω) (a ω) ∧ GoodSpace (cfg ω) N (d ω) (R ω) (a ω) (s ω) ∧
      (∀ e ∈ (d ω).suffix.toFinset, e.Incident (cover ω (owner ω e))) ∧ ((a ω).comparison.card = benchmark (J ω) (a ω).F) ∧
      ((a ω).comparison.card:ℚ)/33 - loss ≤ rankCutoff (cfg ω) N (d ω) (a ω) u ∧ intensityBudget N (a ω) (s ω) ≤ budget) :
    (∀ ω z, returned cap (d ω) z ⊆ (d ω).suffix.toFinset ∧ (returned cap (d ω) z).card ≤ cap) ∧
    (∑ ω ∈ worlds, ((mean (arrivalBias (cfg ω) N (d ω).training) (fun z =>
       if optimumWeight (internalEdges (returned cap (d ω) z) (a ω).F) (fun _ => 1) ≤ (benchmark (J ω) (a ω).F:ℚ)/33-loss ∨ small ≤ (rawSelected (d ω) z).card ∨ small ≤ (returned cap (d ω) z).card then 1 else 0):ℚ):ℝ)) / worlds.card ≤
       (ξ+∑ i ∈ range N,eps i) + exp (-2*(u:ℝ)^2/k) + exp (budget-small*Real.log 2) := by
  let badTrain := other ∪ (range N).biUnion bad
  have bounds := training_bad_probability worlds other N history bad eps hε ξ extra sub adapted conditional
  apply physical_acquisition worlds badTrain nonempty cfg N cap small fits d nonnegative J a R s k hk owner cover u loss hu _ budget bounds
  intro w hw ok
  apply good w hw (fun h => ok (mem_union_left _ h))
  intro i hi h; exact ok (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,h⟩))

/-- With a cover of size at most twice the rank, a deviation γr costs
`exp(-γ²r)`. A size target above twice the intensity budget plus twice r
costs `exp(-r)`; the actual hard cap may still be any larger number. -/
theorem normalized_hash_tails (k K : ℕ) (r γ budget : ℝ) (hk : 0 < k) (hk' : (k:ℝ) ≤ 2*r)
    (space : 2*(budget+r) ≤ K) :
    exp (-2*(γ*r)^2/k) + exp (budget-K*Real.log 2) ≤ exp (-γ^2*r)+exp (-r) := by
  have pos : (0:ℝ)<k := by exact_mod_cast hk
  have hr : 0 ≤ r := by linarith
  apply add_le_add <;> apply Real.exp_le_exp.mpr
  · apply (div_le_iff₀ pos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hk' (mul_nonneg (sq_nonneg γ) hr)]
  · have lg : (1:ℝ)/2≤Real.log 2 := by have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2); norm_num at h ⊢; linarith
    nlinarith [mul_nonneg (Nat.cast_nonneg K : (0:ℝ)≤K) (sub_nonneg.mpr lg)]

end MatchingPTAS.Acquisition
