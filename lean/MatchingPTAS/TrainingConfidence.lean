import MatchingPTAS.TrainingSchedule

/-! A polynomial number of calls and stages can share one confidence
parameter. The integer cutoff in the degree and moment estimates stays
linear in the logarithmic parameter used by the streaming space bound. -/
namespace MatchingPTAS.Concentration
open Real

noncomputable def confidenceLevel (A : ℝ) (k n : ℕ) (δ : ℝ) :=
  ⌈Real.log (A*(1+n)^k/δ)⌉₊ + 1

theorem confidence_level_bound {A δ : ℝ} (hA : 1≤A) (hd : 0<δ) (du : δ≤1) (k n : ℕ) :
    let ℓ := confidenceLevel A k n δ
    0<ℓ ∧ A*(1+n)^k*exp (-(ℓ:ℝ)) ≤ δ ∧
      (ℓ:ℝ) ≤ (2+log A+k)*(1+log ((1+n)/δ)) := by
  let B := A*(1+(n:ℝ))^k
  have ap : 0<A := zero_lt_one.trans_le hA
  have nx : (1:ℝ)≤1+n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have bp : 1≤B := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ nx)
  have bpos : 0<B := zero_lt_one.trans_le bp
  have rate : 1≤B/δ := (one_le_div hd).mpr (du.trans bp)
  let ℓ := confidenceLevel A k n δ
  have major : log (B/δ) ≤ (ℓ:ℝ) := by
    have h := Nat.le_ceil (log (B/δ))
    dsimp [ℓ,confidenceLevel,B] at *;push_cast;linarith
  have limit : (ℓ:ℝ)≤log (B/δ)+2 := by
    have h := Nat.ceil_lt_add_one (Real.log_nonneg rate)
    dsimp [ℓ,confidenceLevel,B] at *;push_cast;linarith
  have eq : log (B/δ) = log A + k*log (1+n) - log δ := by
    rw [Real.log_div bpos.ne' hd.ne',Real.log_mul ap.ne' (pow_pos (zero_lt_one.trans_le nx) k).ne',Real.log_pow]
  have logδ := Real.log_nonpos hd.le du
  have logA := Real.log_nonneg hA
  have logn := Real.log_nonneg nx
  have logboth := Real.log_nonneg ((one_le_div hd).mpr (du.trans nx))
  refine ⟨Nat.zero_lt_succ _,?_,?_⟩
  · change B*exp (-(ℓ:ℝ)) ≤ δ
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have cap := Real.exp_le_exp.mpr major
    rw [Real.exp_log (div_pos bpos hd)] at cap
    simpa [mul_comm] using (div_le_iff₀ hd).mp cap
  · change (ℓ:ℝ)≤_
    apply limit.trans
    rw [eq,Real.log_div (zero_lt_one.trans_le nx).ne' hd.ne'] at *
    nlinarith only [logA,logn,logδ,Nat.cast_nonneg (α:=ℝ) k,
      mul_nonneg logA logboth,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (neg_nonneg.mpr logδ)]

end MatchingPTAS.Concentration
