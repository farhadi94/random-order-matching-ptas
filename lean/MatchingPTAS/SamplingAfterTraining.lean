import MatchingPTAS.SamplingHistoryUnion

/-! # Removing the conditioning on the frozen training history -/
noncomputable section
namespace MatchingPTAS.Sampling
open Finset
variable {Ω E : Type*} [DecidableEq Ω] [Fintype E] [DecidableEq E]

/-- Each training history may freeze a different public archive probability, a
different eligible graph, and a different approximation target. Conditioning
and averaging are valid for that same random hash, even when training fails. -/
theorem after_training (worlds badTrain : Finset Ω) (nonempty : worlds.Nonempty)
    (p : Ω → E → ℚ) (hp : ∀ ω ∈ worlds, ∀ e, 0 ≤ p ω e ∧ p ω e ≤ 1)
    (L : ℕ) (badRank : Ω → (E → Bool) → Prop) [∀ ω, DecidablePred (badRank ω)]
    (R T ξ : ℝ) (nn : 0 ≤ R+T) (bad : (badTrain.card:ℝ) ≤ ξ*worlds.card)
    (rank : ∀ ω ∈ worlds, ω ∉ badTrain → ((mean (p ω) (fun z => if badRank ω z then 1 else 0):ℚ):ℝ) ≤ R)
    (space : ∀ ω ∈ worlds, ω ∉ badTrain → ((mean (p ω) (fun z => if L ≤ acceptedCount z then 1 else 0):ℚ):ℝ) ≤ T) :
    (∑ ω ∈ worlds, ((mean (p ω) (fun z => if badRank ω z ∨ L ≤ acceptedCount z then 1 else 0):ℚ):ℝ)) / worlds.card ≤ ξ+R+T := by
  classical
  let fail (ω : Ω) := ((mean (p ω) (fun z => if badRank ω z ∨ L ≤ acceptedCount z then 1 else 0):ℚ):ℝ)
  have all (ω : Ω) (hω : ω ∈ worlds) : fail ω ≤ 1 := by
    have h := mean_mono (p ω) (hp ω hω) (fun z => (show (if badRank ω z ∨ L ≤ acceptedCount z then (1:ℚ) else 0) ≤ 1 by split <;> norm_num))
    rw [mean_const] at h; dsimp [fail]; exact_mod_cast h
  have point (ω : Ω) (hω : ω ∈ worlds) : fail ω ≤ (if ω ∈ badTrain then 1 else 0)+(R+T) := by
    by_cases b : ω ∈ badTrain
    · rw [if_pos b]; linarith [all ω hω]
    · rw [if_neg b, zero_add]; exact same_hash_union _ (hp ω hω) L (badRank ω) R T (rank ω hω b) (space ω hω b)
  have tot := Finset.sum_le_sum (s := worlds) point
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one] at tot
  have small : (((worlds.filter (fun ω => ω ∈ badTrain)).card):ℝ) ≤ badTrain.card := by exact_mod_cast (Finset.card_le_card (show worlds.filter (fun ω => ω ∈ badTrain) ⊆ badTrain from fun _ h => (mem_filter.mp h).2))
  have pos : (0:ℝ) < worlds.card := by exact_mod_cast nonempty.card_pos
  apply (div_le_iff₀ pos).mpr; change (∑ ω ∈ worlds, fail ω) ≤ _
  nlinarith

end MatchingPTAS.Sampling
