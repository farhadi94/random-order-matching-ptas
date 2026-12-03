import MatchingPTAS.WeightLiveBank
import MatchingPTAS.UnknownLength
import MatchingPTAS.ResourceCopies

/-! Allocate failure probability using the public integer confidence and
evaluate the unknown-length reserve exactly with integer arithmetic. -/
namespace MatchingPTAS.WeightBlocks
open UnknownLength

def level (b n h : ℕ) := h+(1+b+b)+(Nat.log 2 n+1)

theorem share_bound (b n h : ℕ) (δ : ℝ) (hd : 0<δ) (precision : 1/δ≤(2:ℝ)^h) :
    (b*(b+Nat.log b n+1):ℕ)*(Real.exp (-(level b n h:ℝ))+Real.exp (-(level b n h:ℝ)))≤δ := by
  let L := Nat.log 2 n+1
  let M := b*(b+Nat.log b n+1)
  have constants : b+1≤2^b := b.lt_two_pow_self
  have count : n+1≤2^L := Nat.lt_pow_succ_log_self (by decide) n
  have x : b+Nat.log b n+1≤(b+1)*(n+1) := by nlinarith only [Nat.log_le_self b n]
  have number : 2*M≤2^(1+b+b+L) := calc
    _ ≤ 2*(2^b*(2^b*2^L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_of_lt b.lt_two_pow_self)
      (x.trans (Nat.mul_le_mul constants count)))
    _ = _ := by simp only [pow_add,pow_one];ring
  have l2 : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have factor : (2:ℝ)^(level b n h)≤Real.exp (level b n h:ℝ) := by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    simpa using mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (level b n h))
  have cost : (2:ℝ)*M*(2:ℝ)^h ≤ (2:ℝ)^(level b n h) := by
    have num : (2:ℝ)*(M:ℝ)≤(2:ℝ)^(1+b+b+L) := by exact_mod_cast number
    apply (mul_le_mul_of_nonneg_right num (by positivity : 0≤(2:ℝ)^h)).trans_eq
    change _ = (2:ℝ)^(h+(1+b+b)+L)
    rw [←pow_add];congr 1;omega
  have risk := (mul_le_mul_of_nonneg_left precision (by positivity : 0≤(2:ℝ)*M)).trans (cost.trans factor)
  have risk' : (2:ℝ)*M/δ ≤ Real.exp (level b n h:ℝ) := by simpa [div_eq_mul_inv] using risk
  have main := (div_le_iff₀ hd).mp risk'
  rw [Real.exp_neg]
  change (M:ℝ)*((Real.exp _)⁻¹+(Real.exp _)⁻¹)≤δ
  rw [show (M:ℝ)*((Real.exp (level b n h:ℝ))⁻¹+(Real.exp (level b n h:ℝ))⁻¹)=2*M/Real.exp (level b n h:ℝ) by ring]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using main)

theorem exact_quota (n b W ℓ : ℕ) :
    quota n (1/(b:ℝ)) W (Real.exp (-(ℓ:ℝ)))=2*n*(W*b*ℓ) := by
  unfold quota
  simp only [Real.exp_neg,one_div,inv_inv,Real.log_exp,div_inv_eq_mul,one_mul]
  rw [←Nat.cast_mul,←Nat.cast_mul,Nat.ceil_natCast]

end MatchingPTAS.WeightBlocks
