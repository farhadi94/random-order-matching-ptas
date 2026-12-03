import MatchingPTAS.CausalPublicSpace
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Reserve enough failure probability for bounded coin retries in a
known-length copy. Tightening its internal confidence by one suffices for
the same unknown-length and weight-block reductions. -/
namespace MatchingPTAS.WeightBlocks
open Resources

theorem retry_share (l : ℕ) :
    Real.exp (-((l+1:ℕ):ℝ))+(1/2:ℝ)^(2*(l+1))≤Real.exp (-(l:ℝ)) := by
  have quarter : (1/2:ℝ)^2≤Real.exp (-1) := by
    rw [Real.exp_neg]
    exact (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).2 (by linarith only [Real.exp_one_lt_three])
  have coin : (1/2:ℝ)^(2*(l+1))≤Real.exp (-((l+1:ℕ):ℝ)) := by
    rw [pow_mul]
    have h:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤(1/2:ℝ)^2) quarter (l+1)
    rwa [←Real.exp_nat_mul,mul_neg_one] at h
  have two : (2:ℝ)≤Real.exp 1:=by linarith only [Real.add_one_le_exp 1]
  have scale : Real.exp (-(l:ℝ))=Real.exp (-((l+1:ℕ):ℝ))*Real.exp 1 := by
    rw [←Real.exp_add];congr 1;push_cast;ring
  calc
    _ ≤ Real.exp (-((l+1:ℕ):ℝ))*2 := by linarith only [coin]
    _ ≤ _ := scale ▸ mul_le_mul_of_nonneg_left two (Real.exp_pos _).le

theorem next_level (b n h : ℕ) : level b n (h+1)=level b n h+1:=by unfold level;omega

theorem retry_steps (b n h : ℕ) :
    2*(level b n h+1)≤(4*b+6)*logBudget n h := by
  have hΛ : 1≤logBudget n h:=Nat.succ_pos _
  have scaled:=Nat.mul_le_mul_left (4*b+4) hΛ
  unfold logBudget level at *
  nlinarith only [scaled]

end MatchingPTAS.WeightBlocks
