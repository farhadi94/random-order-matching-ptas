import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Rational polynomials for approximating the isolated-vertex indicator on nonnegative
integer degrees. The product at x is ∏_{i=1}^m (1−x/i). Its absolute value never exceeds
exp(x), and for a fixed positive x it tends to zero. Scaling the argument gives an
arbitrarily small exponential envelope. -/
namespace MatchingPTAS.DegreePolynomial
open Filter
open scoped Topology

private noncomputable def value (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => value x m * (1-x/(m+1 : ℝ))

private theorem factorial_bound (x : ℝ) (hx : 0 ≤ x) (m : ℕ) (hr : (m : ℝ) ≤ x) :
    |value x m| ≤ x^m/m.factorial := by
  induction m with
  | zero => simp [value]
  | succ m ih =>
    push_cast at hr
    have hpos : (0 : ℝ) < m+1 := by positivity
    have hn : 1 ≤ x/(m+1 : ℝ) := (one_le_div hpos).mpr hr
    rw [value, abs_mul, abs_of_nonpos (by linarith : 1-x/(m+1 : ℝ) ≤ 0)]
    calc
      _ ≤ (x^m/m.factorial)*(x/(m+1 : ℝ)) := mul_le_mul (ih (by linarith)) (by linarith)
        (by linarith) (by positivity)
      _ = _ := by rw [Nat.factorial_succ, pow_succ]; push_cast; rw [div_mul_div_comm]; congr 1; ring

private theorem uniform_bound (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : |value x m| ≤ Real.exp x := by
  induction m with
  | zero => simpa [value] using Real.one_le_exp hx
  | succ m ih =>
    by_cases h : (m+1 : ℝ) ≤ x
    · exact (factorial_bound x hx (m+1) (by exact_mod_cast h)).trans
        (Real.pow_div_factorial_le_exp x hx _)
    · have hn : x/(m+1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (le_of_not_ge h)
      have hx' : 0 ≤ x/(m+1 : ℝ) := by positivity
      rw [value, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-x/(m+1 : ℝ))]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans ih

private noncomputable def H (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, (1 / ((i : ℝ)+1))

private theorem tail (x : ℝ) (L : ℕ) (hL : x ≤ L) (m : ℕ) (hLm : L ≤ m) :
    |value x m| ≤ |value x L| *Real.exp (-x*(H m-H L)) := by
  induction m, hLm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hpos : (0 : ℝ) < m+1 := by positivity
    have q : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hLE : x ≤ (m : ℝ)+1 := by linarith
    have hn := (div_le_one hpos).mpr hLE
    rw [value, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-x/(m+1 : ℝ))]
    calc
      _ ≤ (|value x L| * Real.exp (-x*(H m-H L))) * Real.exp (-x/(m+1 : ℝ)) := by
        apply mul_le_mul ih _ (by linarith) (by positivity)
        simpa only [sub_eq_add_neg, neg_div, add_comm] using Real.add_one_le_exp (-x/(m+1 : ℝ))
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        have hh : H (m+1) = H m + 1/((m : ℝ)+1) := Finset.sum_range_succ _ _
        rw [hh]
        ring_nf

private theorem value_tends_zero (x : ℝ) (hx : 0 < x) : Tendsto (fun m => |value x m|) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := exists_nat_ge x
  have hH : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have harg : Tendsto (fun m => -x*(H m-H L)) atTop atBot := by
    apply (tendsto_const_mul_atBot_of_neg (by linarith : -x < 0)).mpr
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-H L) hH
  have hlim := (tendsto_const_nhds (x := |value x L|) (f := atTop (α := ℕ))).mul
    (Real.tendsto_exp_atBot.comp harg)
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (g := fun m => |value x L| * Real.exp (-x*(H m-H L)))
  · filter_upwards [eventually_ge_atTop L] with m hm using tail x L hL m hm
  · simpa using hlim

/-- A polynomial over the rationals, evaluated at a real argument through the standard
embedding. The positive scale c is independent of the approximation accuracy. -/
private noncomputable def polynomial (c : ℕ) : ℕ → Polynomial ℚ
  | 0 => 1
  | m+1 => polynomial c m * (1 - Polynomial.X * Polynomial.C ((c : ℚ)*(m+1))⁻¹)

private theorem eval_polynomial (c m : ℕ) (x : ℝ) :
    (polynomial c m).eval₂ (Rat.castHom ℝ) x = value (x/(c : ℝ)) m := by
  induction m with
  | zero => simp [polynomial, value]
  | succ m ih =>
    simp only [polynomial, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_X, Polynomial.eval₂_C, ih, value, map_inv₀, map_mul, map_add,
      map_natCast, map_one]
    simp [div_eq_mul_inv, mul_assoc, mul_comm]

private theorem value_zero (m : ℕ) : value 0 m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [value, ih]

/-- An arbitrarily accurate polynomial approximation of the zero-degree indicator,
with exponentially weighted pointwise error on all nonnegative integer degrees. -/
theorem approx_zero {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) :
    ∃ P : Polynomial ℚ, P.eval₂ (Rat.castHom ℝ) (0 : ℝ) = 1 ∧ ∀ k : ℕ,
      |P.eval₂ (Rat.castHom ℝ) (k : ℝ) - (if k = 0 then 1 else 0)| ≤ ξ*Real.exp (a*k) := by
  obtain ⟨c, hc⟩ := exists_nat_one_div_lt ha
  let C : ℝ := c+1
  have hC : 0 < C := by dsimp [C]; positivity
  change 1/C < a at hc
  have hdec : Tendsto (fun k : ℕ => Real.exp ((1/C-a)*k)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith : 1/C-a < 0)).2
      tendsto_natCast_atTop_atTop)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hdec.eventually_le_const hξ)
  have small : ∀ᶠ m : ℕ in atTop, ∀ k ∈ Finset.range K, 0 < k → |value (k/C) m| ≤ ξ := by
    rw [Filter.eventually_all_finset]
    intro k _
    by_cases hk : 0 < k
    · filter_upwards [(value_tends_zero (k/C) (by exact div_pos (by exact_mod_cast hk) hC)).eventually_le_const hξ] with m hm
      exact fun _ => hm
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hk h))
  obtain ⟨m,hm⟩ := small.exists
  refine ⟨polynomial (c+1) m, by rw [eval_polynomial, zero_div, value_zero], ?_⟩
  intro k
  rw [eval_polynomial]
  push_cast
  change |value (k/C) m - _| ≤ _
  by_cases hk : k = 0
  · subst k
    simp [value_zero, hξ.le]
  · simp only [hk, if_false, sub_zero]
    by_cases hks : k < K
    · have h := hm k (Finset.mem_range.mpr hks) (Nat.pos_of_ne_zero hk)
      exact h.trans (le_mul_of_one_le_right hξ.le (Real.one_le_exp (by positivity)))
    · have h := mul_le_mul_of_nonneg_right (hK k (by omega)) (Real.exp_pos (a*k)).le
      rw [← Real.exp_add] at h
      have eq : (1/C-a)*k+a*k = k/C := by ring
      exact (uniform_bound (k/C) (by positivity) m).trans (eq ▸ h)

end MatchingPTAS.DegreePolynomial
