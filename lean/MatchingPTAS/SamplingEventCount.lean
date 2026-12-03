import MatchingPTAS.SamplingConcentration

/-! # Concentration of the total weight of exceptional vertices at one scale

The events may overlap. Only their marginal probabilities, the weight per event,
and the maximum number of event indicators affected by a single coordinate enter.
-/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset
variable {A I : Type*} [Fintype A] [Fintype I] [Nonempty A] {n : ℕ}

def eventWeight (w : I → ℝ) (occurs : I → (Fin n → A) → Bool) (z : Fin n → A) : ℝ :=
  ∑ i, w i * (if occurs i z then 1 else 0)

omit [Fintype A] [Nonempty A] in
/-- Changing one coordinate affects at most `B j` events of weight at most `W` each. -/
theorem eventWeight_differences (w : I → ℝ) (occurs : I → (Fin n → A) → Bool)
    (W : ℝ) (hW : 0 ≤ W) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ W) (B : Fin n → ℕ)
    (locality : ∀ j x y, (∀ l, l ≠ j → x l = y l) →
      (univ.filter (fun i => occurs i x ≠ occurs i y)).card ≤ B j) :
    BoundedDifferences (fun j => (B j : ℝ) * W) (eventWeight w occurs) := by
  classical
  intro j x y hxy
  have hpoint (i : I) : w i * (if occurs i x then (1:ℝ) else 0) ≤
      w i * (if occurs i y then 1 else 0) + (if occurs i x ≠ occurs i y then W else 0) := by
    cases hx : occurs i x <;> cases hy : occurs i y
    · simp
    · simpa using add_nonneg (hw i).1 hW
    · simpa using (hw i).2
    · simp
  have hl := Finset.sum_le_sum (s := univ) (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter (s := univ) (fun i => occurs i x ≠ occurs i y) (fun _ => W), Finset.sum_const, nsmul_eq_mul] at hl
  have card : ((univ.filter (fun i => occurs i x ≠ occurs i y)).card : ℝ) ≤ (B j : ℝ) := by exact_mod_cast locality j x y hxy
  exact hl.trans (add_le_add_right (mul_le_mul_of_nonneg_right card hW) _)

/-- Under independent coordinate draws, the total weight of events is at most its
marginal upper bound plus `u`, except with the stated one-sided probability. -/
theorem exceptional_weight_tail (μ : Fin n → PMF A) (w : I → ℝ) (occurs : I → (Fin n → A) → Bool)
    (W : ℝ) (hW : 0 ≤ W) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ W) (B : Fin n → ℕ)
    (locality : ∀ j x y, (∀ l, l ≠ j → x l = y l) →
      (univ.filter (fun i => occurs i x ≠ occurs i y)).card ≤ B j)
    (ρ : I → ℝ) (rare : ∀ i, productMean μ (fun z => if occurs i z then 1 else 0) ≤ ρ i)
    (u : ℝ) (hu : 0 ≤ u) (hV : 0 < ∑ j, ((B j : ℝ)*W)^2) :
    productMean μ (fun z => if (∑ i, w i * ρ i) + u ≤ eventWeight w occurs z then 1 else 0) ≤
      Real.exp (-2*u^2/(∑ j, ((B j : ℝ)*W)^2)) := by
  have hex : productMean μ (eventWeight w occurs) ≤ ∑ i, w i * ρ i := by
    unfold eventWeight; rw [product_sum]; simp_rw [product_scale]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (rare i) (hw i).1)
  apply le_trans _ (bounded_differences_upper μ (eventWeight w occurs) _ (fun j => by positivity)
    (eventWeight_differences w occurs W hW hw B locality) u hu hV)
  apply product_mono; intro z; split_ifs <;> linarith

end MatchingPTAS.Concentration
