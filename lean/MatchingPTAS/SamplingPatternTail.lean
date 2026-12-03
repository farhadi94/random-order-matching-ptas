import MatchingPTAS.SamplingConcentration
import MatchingPTAS.SamplingEstimator

/-! # A one-scale tail bound for the actual two-interval pattern estimator

The cost of a physical coordinate is the sum of the absolute normalized coefficients
of terms using that label. Patterns can overlap, and coefficients can be signed.
-/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset

/-- The iterated product expectation equals the single finite sum over outcomes. -/
theorem productMean_explicit {n : ℕ} {A : Type*} [Fintype A] (μ : Fin n → PMF A)
    (f : (Fin n → A) → ℝ) : productMean μ f =
      ∑ z : Fin n → A, (∏ j, (μ j (z j)).toReal) * f z := by
  classical
  let atom (z : Fin n → A) (j : Fin n) (a : A) : ℝ := if a = z j then 1 else 0
  have expand (y : Fin n → A) : f y = ∑ z : Fin n → A, f z * ∏ j, atom z j (y j) := by
    have a (z : Fin n → A) : (∏ j, atom z j (y j)) = if y = z then 1 else 0 := by
      by_cases h : y = z
      · subst z; simp [atom]
      · obtain ⟨j, hj⟩ := Classical.not_forall.mp (fun hh : ∀ j, y j = z j => h (funext hh))
        have hz : atom z j (y j) = 0 := by simp [atom, hj]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, if_neg h]
    simp only [a]; simp
  conv_lhs => enter [2]; change fun y => f y; ext y; rw [expand]
  simp_rw [product_sum, product_scale]
  apply Finset.sum_congr rfl; intro z _; rw [product_test μ (atom z), mul_comm]; congr 1
  apply Finset.prod_congr rfl; intro j _; simp [oneMean, atom]

/-- One categorical clock per physical label, with the two actual interval probabilities. -/
def phaseLaw (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) : PMF (Option Bool) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (Sampling.phaseMass a b z)) (by
    have h := Sampling.phaseMass_is_probability a b ha hb hab
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => by exact_mod_cast h.1 z)]
    norm_cast; simp [h.2])

theorem phaseLaw_mean {n : ℕ} (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    (f : (Fin n → Option Bool) → ℚ) :
    productMean (fun _ : Fin n => phaseLaw a b ha hb hab) (fun z => (f z : ℝ)) =
      (Sampling.clockMean a b f : ℝ) := by
  rw [productMean_explicit]; unfold Sampling.clockMean; push_cast
  have h (z) : ((phaseLaw a b ha hb hab) z).toReal = (Sampling.phaseMass a b z : ℝ) :=
    ENNReal.toReal_ofReal (by exact_mod_cast (Sampling.phaseMass_is_probability a b ha hb hab).1 z)
  simp_rw [h]

variable {I : Type*} [Fintype I] {n : ℕ}

def termSum (w : I → ℚ) (M : I → Finset (Fin n)) (j : I → Fin n) (z : Fin n → Option Bool) : ℚ :=
  ∑ i, w i * (if Sampling.observed (M i) {j i} z then 1 else 0)

def influence (w : I → ℚ) (M : I → Finset (Fin n)) (j : I → Fin n) (e : Fin n) : ℝ :=
  ∑ i, if e ∈ M i ∨ e = j i then |(w i : ℝ)| else 0

theorem term_differences (w : I → ℚ) (M : I → Finset (Fin n)) (j : I → Fin n) :
    BoundedDifferences (influence w M j) (fun z => (termSum w M j z : ℝ)) := by
  intro e z y hzy
  have hout (i : I) (he : ¬(e ∈ M i ∨ e = j i)) :
      Sampling.observed (M i) {j i} z ↔ Sampling.observed (M i) {j i} y := by
    have hs (a : Fin n) (ha : a ∈ M i ∨ a = j i) : z a = y a := hzy a (by rintro rfl; exact he ha)
    constructor <;> intro h
    · exact ⟨fun a ha => (hs a (Or.inl ha)).symm.trans (h.1 a ha), fun a ha => (hs a (Or.inr (by simpa using ha))).symm.trans (h.2 a ha)⟩
    · exact ⟨fun a ha => (hs a (Or.inl ha)).trans (h.1 a ha), fun a ha => (hs a (Or.inr (by simpa using ha))).trans (h.2 a ha)⟩
  simp only [termSum, influence, Rat.cast_sum, Rat.cast_mul, apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero]
  rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro i _
  by_cases he : e ∈ M i ∨ e = j i
  · simp only [if_pos he]; split_ifs <;> simp <;> linarith [neg_abs_le (w i : ℝ), le_abs_self (w i : ℝ), abs_nonneg (w i : ℝ)]
  · simp [if_neg he, hout i he]

/-- For the actual categorical estimator the center is the exact signed sum of the
original coefficients. The denominator tracks overlaps of physical labels. -/
theorem neighbor_estimator_tail (a b : ℚ) (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 1)
    (M : I → Finset (Fin n)) (j : I → Fin n) (disj : ∀ i, j i ∉ M i) (coef : I → ℚ) (u : ℚ) (hu : 0 ≤ u)
    (hV : 0 < ∑ e, (influence (fun i => coef i / (a^(M i).card * b)) M j e)^2) :
    ((Sampling.clockMean a b (fun z => if u ≤ |termSum (fun i => coef i / (a^(M i).card * b)) M j z - ∑ i, coef i| then 1 else 0) : ℚ) : ℝ)
       ≤ 2 * Real.exp (-2*(u:ℝ)^2/(∑ e, (influence (fun i => coef i / (a^(M i).card * b)) M j e)^2)) := by
  let w (i : I) := coef i / (a^(M i).card * b)
  let μ := phaseLaw a b ha.le hb.le hab
  have hmean : productMean (fun _ : Fin n => μ) (fun z => (termSum w M j z : ℝ)) = ((∑ i, coef i : ℚ) : ℝ) := by
    rw [phaseLaw_mean]; exact congrArg (fun v : ℚ => (v : ℝ)) (Sampling.neighbor_estimator_unbiased a b ha hb hab M j disj coef)
  have hi (e : Fin n) : 0 ≤ influence w M j e := Finset.sum_nonneg fun i _ => by split <;> positivity
  have h := bounded_differences_abs (fun _ : Fin n => μ) _ _ hi (term_differences w M j) (u:ℝ) (by exact_mod_cast hu) hV
  rw [hmean] at h
  rw [← phaseLaw_mean a b ha.le hb.le hab _]
  convert h using 2; funext z; simp only [apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero]
  apply if_congr _ rfl rfl; norm_cast

end MatchingPTAS.Concentration
