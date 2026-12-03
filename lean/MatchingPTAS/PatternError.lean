import MatchingPTAS.DegreeCutoff
import MatchingPTAS.LocalPatterns
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Error per rooted image when indicators at its vertices are replaced by
rational degree polynomials. The constants are uniform in the accuracy. -/
namespace MatchingPTAS.LocalPatterns

theorem abs_coeff (Q : Finset E) [DecidableEq E] (f : Finset E → ℚ)
    (hf : ∀ T ⊆ Q, |f T| ≤ 1) : |coeff f Q| ≤ 2^Q.card := by
  unfold coeff
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _T ∈ Q.powerset, (1:ℚ) := Finset.sum_le_sum (fun T hT => by
      simpa [abs_mul, abs_pow] using hf T (Finset.mem_powerset.mp hT))
    _ = _ := by simp

private theorem abs_product_error {ι : Type*} (S : Finset ι) (p b : ι → ℝ)
    {η E : ℝ} (he : 1 ≤ E) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hb : ∀ i ∈ S, |b i| ≤ 1) (herr : ∀ i ∈ S, |p i-b i| ≤ η*E) :
    |(∏ i ∈ S, p i) - ∏ i ∈ S, b i| ≤ η*(3*E)^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hη
  | @insert i S hi ih =>
    have hiS : ∀ j ∈ S, j ∈ insert i S := fun _ h => Finset.mem_insert_of_mem h
    have prev := ih (fun j h => hb _ (hiS j h)) (fun j h => herr _ (hiS j h))
    have eb := herr i (Finset.mem_insert_self _ _)
    have bi := hb i (Finset.mem_insert_self _ _)
    have hE : 0 ≤ E := by linarith
    have hp : |p i| ≤ 2*E := by
      calc
        _ = |(p i-b i) + b i| := by congr 1; ring
        _ ≤ |p i-b i|+|b i| := abs_add_le _ _
        _ ≤ η*E+1 := add_le_add eb bi
        _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hη1) hE]
    have prodBound : |∏ j ∈ S, b j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j h => hb _ (hiS j h))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    calc
      _ = |p i*((∏ j ∈ S, p j)-∏ j ∈ S, b j) + (p i-b i)*(∏ j ∈ S, b j)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (2*E)*(η*(3*E)^S.card) + (η*E)*1 := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul hp prev (abs_nonneg _) (by positivity))
          (mul_le_mul eb prodBound (abs_nonneg _) (by positivity))
      _ ≤ _ := by
        have big : 1 ≤ (3*E)^S.card := one_le_pow₀ (by linarith)
        nlinarith only [mul_nonneg (mul_nonneg hη hE) (sub_nonneg.mpr big)]

/-- Simultaneously for every finite image, with no bound on the input degrees.
One can use the same polynomial when the factors come from two overlapping
patterns by taking the index type to distinguish their occurrences. -/
theorem cutoff_product_approximation (d : ℕ) {a ξ : ℝ} (ha : 0 < a)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ P : Polynomial ℚ, ∀ {ι : Type} (S : Finset ι) (deg : ι → ℕ) (k : ℕ),
      (∀ i ∈ S, deg i ≤ k) →
      |(∏ i ∈ S, P.eval₂ (Rat.castHom ℝ) (deg i : ℝ)) -
        ∏ i ∈ S, (if deg i ≤ d then (1:ℝ) else 0)| ≤
        ξ*3^S.card*Real.exp (S.card*(a*k)) := by
  obtain ⟨P, hp⟩ := DegreePolynomial.approx_cutoff d ha hξ
  refine ⟨P,fun S deg k hd => ?_⟩
  have h (i) (hi : i ∈ S) := (hp (deg i)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hd i hi)) ha.le)) hξ.le)
  have hh := abs_product_error S _ _ (Real.one_le_exp (mul_nonneg ha.le (Nat.cast_nonneg k)))
    hξ.le hξ1 (fun i _ => by split_ifs <;> norm_num) h
  simpa only [mul_pow, ← Real.exp_nat_mul, mul_assoc] using hh

end MatchingPTAS.LocalPatterns
