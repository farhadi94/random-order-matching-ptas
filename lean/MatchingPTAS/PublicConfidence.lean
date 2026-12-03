import MatchingPTAS.ConfidenceAllocation

/-! Bit precision of the public failure parameter. -/
namespace MatchingPTAS.WeightBlocks

noncomputable def confidenceBits (δ : ℝ) := ⌈Real.log (1/δ)/Real.log 2⌉₊

theorem confidence_bits (δ : ℝ) (hd : 0<δ) (small : δ≤1) :
    1/δ≤(2:ℝ)^confidenceBits δ ∧
    (confidenceBits δ:ℝ)≤Real.log (1/δ)/Real.log 2+1 := by
  have positive := Real.log_pos (by norm_num : (1:ℝ)<2)
  have l := Nat.le_ceil (Real.log (1/δ)/Real.log 2)
  have val := (div_le_iff₀ positive).mp l
  dsimp only [confidenceBits]
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow];exact val
  · exact (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg ((one_le_div hd).mpr small)) positive.le)).le

end MatchingPTAS.WeightBlocks
