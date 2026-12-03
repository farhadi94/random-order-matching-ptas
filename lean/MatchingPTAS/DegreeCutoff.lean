import MatchingPTAS.DegreePolynomial
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! An exact cutoff on the accepted degrees and exponentially weighted error on
the entire rejected tail. All coefficients are rational. -/
namespace MatchingPTAS.DegreePolynomial

private theorem product_error {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    (E η : ℝ) (hE : 1 ≤ E) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hu : ∀ i ∈ S, |u i| ≤ η*E) :
    |1 - ∏ i ∈ S, (1-u i)| ≤ η*(3*E)^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hη
  | @insert i S hi ih =>
    let v := ∏ j ∈ S, (1-u j)
    have hv : |1-v| ≤ η*(3*E)^S.card := ih (fun j h => hu j (Finset.mem_insert_of_mem h))
    have h := hu i (Finset.mem_insert_self _ _)
    have hE0 : 0 ≤ E := by linarith
    have huE : |u i| ≤ E := h.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hη') hE0])
    have hu1 : |1-u i| ≤ 1+E := by
      calc
        _ ≤ |(1:ℝ)| + |u i| := abs_sub _ _
        _ ≤ _ := by rw [abs_one]; linarith
    have hpow : 1 ≤ (3*E)^S.card := one_le_pow₀ (by linarith)
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    change |1-(1-u i)*v| ≤ _
    rw [show 1-(1-u i)*v = u i+(1-u i)*(1-v) by ring]
    calc
      _ ≤ |u i| + |(1-u i)*(1-v)| := abs_add_le _ _
      _ ≤ η*E+(1+E)*(η*(3*E)^S.card) := by
        rw [abs_mul]
        exact add_le_add h (mul_le_mul hu1 hv (abs_nonneg _) (by linarith))
      _ ≤ _ := by
        have hsmall : η*E ≤ η*E*(3*E)^S.card := le_mul_of_one_le_right (mul_nonneg hη hE0) hpow
        have hbig : 0 ≤ η*(E-1)*(3*E)^S.card := by positivity
        nlinarith only [hsmall,hbig]

private noncomputable def cutoff (d : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  1 - ∏ j ∈ Finset.range (d+1), (1 - P.comp (Polynomial.X - (j : Polynomial ℚ)))

private theorem eval_cutoff (d : ℕ) (P : Polynomial ℚ) (x : ℝ) :
    (cutoff d P).eval₂ (Rat.castHom ℝ) x =
      1 - ∏ j ∈ Finset.range (d+1), (1 - P.eval₂ (Rat.castHom ℝ) (x-j)) := by
  let φ := Polynomial.eval₂RingHom (Rat.castHom ℝ) x
  change φ (1 - _) = _
  rw [map_sub, map_one, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [map_sub, map_one]
  change 1 - Polynomial.eval₂ _ x _ = _
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_natCast]

/-- This is the rational-polynomial cutoff approximation used in the local
eligibility estimator. There is no degree cap on the input k. -/
theorem approx_cutoff (d : ℕ) {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) :
    ∃ Q : Polynomial ℚ, ∀ k : ℕ,
      |Q.eval₂ (Rat.castHom ℝ) (k : ℝ) - (if k ≤ d then 1 else 0)| ≤ ξ*Real.exp (a*k) := by
  let N := d+1
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  let η := min 1 (ξ/3^N)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨P, hzero, hP⟩ := approx_zero (div_pos ha hN) hη
  refine ⟨cutoff d P, ?_⟩
  intro k
  rw [eval_cutoff]
  by_cases hk : k ≤ d
  · have hj : k ∈ Finset.range (d+1) := Finset.mem_range.mpr (by omega)
    have hz : (∏ j ∈ Finset.range (d+1), (1-P.eval₂ (Rat.castHom ℝ) ((k:ℝ)-j))) = 0 :=
      Finset.prod_eq_zero hj (by simp [hzero])
    simp only [hk, if_true, hz, sub_zero, sub_self, abs_zero]
    positivity
  · simp only [hk, if_false, sub_zero]
    let E := Real.exp (a/N*k)
    have hE : 1 ≤ E := Real.one_le_exp (by positivity)
    have h (j) (hj : j ∈ Finset.range (d+1)) :
        |P.eval₂ (Rat.castHom ℝ) ((k:ℝ)-j)| ≤ η*E := by
      have hjk : j < k := by have := Finset.mem_range.mp hj; omega
      have hle := hP (k-j)
      rw [if_neg (by omega), sub_zero, Nat.cast_sub hjk.le] at hle
      refine hle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hη.le)
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg j)) (by positivity)
    have h0 := product_error (Finset.range (d+1)) _ E η hE hη.le (min_le_left _ _) h
    rw [Finset.card_range, mul_pow] at h0
    apply h0.trans
    change η*(3^N*E^N) ≤ _
    rw [← mul_assoc]
    have hηξ : η*3^N ≤ ξ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hpow : E^N = Real.exp (a*k) := by
      rw [show E = _ from rfl, ← Real.exp_nat_mul]
      congr 1
      field_simp
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hηξ (Real.exp_pos _).le

end MatchingPTAS.DegreePolynomial
