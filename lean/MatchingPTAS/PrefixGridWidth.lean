import MatchingPTAS.PrefixGridLookup
import MatchingPTAS.WeightPublicParameters

/-! Evaluation of the horizon grid uses logarithmic-size integer lengths,
including its last few horizons above the maximum possible input size. -/
namespace MatchingPTAS.UnknownLength
open Resources WeightBlocks

theorem length_word (f : ℚ) (j : ℕ) :
    let a := max 2 ⌈f⌉₊
    rationalLength f j ≤ a^j := by
  intro a
  have big : f≤(a:ℚ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈f⌉₊)
  induction j with
  | zero => simp [rationalLength]
  | succ j ih =>
    change ⌈f*(rationalLength f j:ℕ)⌉₊≤ _
    apply Nat.ceil_le.mpr
    push_cast
    have h : (rationalLength f j:ℚ)≤a^j := by exact_mod_cast ih
    exact (mul_le_mul_of_nonneg_right big (Nat.cast_nonneg _)).trans
      (by rw [pow_succ'];exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

theorem prefix_lengths_fit (b : ℕ) (hb : 1<b) :
    let f : ℚ := 1+(1/(b:ℚ))/(b^b:ℕ)
    ∃K : ℕ,∀n h j,0<n → j<bankSize n (f:ℝ) → Fits (K*logBudget n h) (rationalLength f j) := by
  intro f
  obtain ⟨d,bounds⟩ := public_parameters b hb
  let a := max 2 ⌈f⌉₊
  refine ⟨a*d+1,?_⟩
  intro n h j hn hj
  have spec := bounds n h hn
  let Λ := logBudget n h
  have pos : 0<Λ := Nat.succ_pos _
  have hsize : bankSize n (f:ℝ)≤d*Λ := by simpa [f,Λ] using spec.2.2.2.2.1
  have id : j≤d*Λ := hj.le.trans hsize
  have width : rationalLength f j≤2^(a*j) := (length_word f j).trans (by
    rw [pow_mul];exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have lim : a*j < (a*d+1)*Λ := by
    have := Nat.mul_le_mul_left a id
    nlinarith only [this,pos]
  exact width.trans_lt (Nat.pow_lt_pow_right (by decide) lim)

end MatchingPTAS.UnknownLength
