import MatchingPTAS.PatternError
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Uniform expectation and concentration envelopes for approximating a
squared eligibility score after independent endpoint sampling. -/
namespace MatchingPTAS.LocalPatterns

/-- Squaring preserves binary answers. A pointwise bound ξB on the unsquared
error yields ξ(2B+B²), with the same small factor ξ even for large B. -/
theorem square_error_of_binary {x b ξ B : ℝ} (hb : b=0 ∨ b=1)
    (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hB : 0 ≤ B) (he : |x-b| ≤ ξ*B) :
    |x^2-b| ≤ ξ*(2*B+B^2) := by
  have id : b^2=b := hb.elim (by rintro rfl; norm_num) (by rintro rfl; norm_num)
  have cap : |b| ≤ 1 := hb.elim (by rintro rfl; norm_num) (by rintro rfl; norm_num)
  have plus : |x+b| ≤ ξ*B+2 := calc
    _ = |(x-b)+(b+b)| := by congr 1;ring
    _ ≤ |x-b|+(|b|+|b|) := (abs_add_le _ _).trans (add_le_add (le_refl _) (abs_add_le _ _))
    _ ≤ _ := by linarith
  calc
    _ = |x-b| * |x+b| := by rw [← abs_mul]; congr 1; nlinarith only [id]
    _ ≤ (ξ*B)*(ξ*B+2) := mul_le_mul he plus (abs_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hξ (sub_nonneg.mpr hξ1)) (sq_nonneg B)]

/-- A fixed polynomial also provides a degree-polynomial envelope for the
McDiarmid truncation. Its coefficients are allowed to depend on the chosen
approximation tolerance. -/
theorem polynomial_growth (P : Polynomial ℚ) :
    ∃ (c : ℝ) (s : ℕ), 0 ≤ c ∧ ∀ k : ℕ,
      |P.eval₂ (Rat.castHom ℝ) (k:ℝ)| ≤ c*(1+k)^s := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨c,s,hc,hp⟩ := ihp
    obtain ⟨d,t,hd,hq⟩ := ihq
    refine ⟨c+d,max s t,add_nonneg hc hd,fun k => ?_⟩
    rw [Polynomial.eval₂_add,add_mul]
    apply (abs_add_le _ _).trans
    have one : (1:ℝ) ≤ 1+k := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    exact add_le_add ((hp k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (le_max_left _ _)) hc))
      ((hq k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (le_max_right _ _)) hd))
  | monomial s c =>
    refine ⟨|(c:ℝ)|,s,abs_nonneg _,fun k => ?_⟩
    rw [Polynomial.eval₂_monomial,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) _) (abs_nonneg _)

/-- The small envelope still has a bounded expectation after multiplying by
the survival probability. The constant is independent of ξ and k. -/
theorem exponential_survival_envelope (s : ℕ) {a p : ℝ} (gap : a<p)
    (h1 : p ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (1+(k:ℝ))^s * Real.exp (a*k) * (1-p)^k ≤ C := by
  let b := p-a
  have hb : 0<b := sub_pos.mpr gap
  obtain ⟨m,hm⟩ := exists_nat_gt (1/b)
  have hmt : 1 ≤ (m:ℝ)*b := (div_le_iff₀ hb).mp hm.le
  have factor (k : ℕ) : (1-p)^k ≤ Real.exp (-p*(k:ℝ)) := by
    rw [mul_comm,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by linarith)
    linarith [Real.add_one_le_exp (-p)]
  let C := Real.exp b * ((m:ℝ)^s * s.factorial)
  refine ⟨C,by dsimp [C]; positivity,fun k => ?_⟩
  have fact := Real.pow_div_factorial_le_exp _ (show 0 ≤ b*(1+k) by positivity) s
  have hp : (b*(1+k))^s ≤ Real.exp (b*(1+k)) * s.factorial :=
    (div_le_iff₀ (by positivity)).mp fact
  have hscale : (1+(k:ℝ))^s ≤ (m:ℝ)^s*(b*(1+k))^s := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmt) (show 0 ≤ 1+(k:ℝ) by positivity)]
  have heq : Real.exp (b*(1+k))*Real.exp ((a-p)*k)=Real.exp b := by
    rw [← Real.exp_add]; congr 1; dsimp [b]; ring
  calc
    _ ≤ (1+(k:ℝ))^s * Real.exp (a*k) * Real.exp (-p*k) :=
      mul_le_mul_of_nonneg_left (factor k) (by positivity)
    _ = (1+(k:ℝ))^s * Real.exp ((a-p)*k) := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
    _ ≤ ((m:ℝ)^s*(Real.exp (b*(1+k))*s.factorial))*Real.exp ((a-p)*k) :=
      mul_le_mul_of_nonneg_right (hscale.trans (mul_le_mul_of_nonneg_left hp (by positivity))) (Real.exp_pos _).le
    _ = C := by dsimp [C]; rw [← heq]; ring

end MatchingPTAS.LocalPatterns
