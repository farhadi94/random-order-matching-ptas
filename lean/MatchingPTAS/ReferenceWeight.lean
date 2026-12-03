import MatchingPTAS.ReferenceSample

/-! The degree cutoff controlling the maximum stage weight is chosen
before the estimator exponent. A later choice of the surviving moment
order therefore does not enter this bound. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open Finset LocalPatterns Concentration
open scoped NNReal

def stageWeight (P : Polynomial ℚ) (r d : ℕ) (H : Finset (Edge n))
    (rule : Fin n → Finset (Edge n) → ℚ) (v : Fin n) :=
  1+|score P r d H v (rule v) - Eligibility.indicator (eligibleCore P r d H rule) v|

theorem stageWeight_sq (P : Polynomial ℚ) (r d : ℕ) (H : Finset (Edge n))
    (rule : Fin n → Finset (Edge n) → ℚ) :
    ∑ v,(stageWeight P r d H rule v-1)^2 =
    ∑ v,(score P r d H v (rule v) - Eligibility.indicator (eligibleCore P r d H rule) v)^2 := by
  simp [stageWeight,sq_abs]

theorem max_weight_confidence (P : Polynomial ℚ) (R d : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p≤1) :
    ∃ (c : ℝ) (s : ℕ), 0<c ∧ ∀ {m n ℓ : ℕ} (e : Fin m → Edge n) (_ : 0<ℓ)
      (rule : (Fin m → Bool) → Fin n → Finset (Edge n) → ℚ) (_ : ∀ z v Q, |rule z v Q|≤1),
      productMean (fun _ : Fin m => sampleCoin p hp') (fun z =>
        if ∃ v,c*(1+ℓ)^s < stageWeight P R d (remaining e z) (rule z) v then 1 else 0) ≤ n*Real.exp (-(ℓ:ℝ)) := by
  classical
  obtain ⟨c,s,hc,growth⟩ := uniform_score_weight P R d
  have ppos : 0<(p:ℝ) := by exact_mod_cast hp
  have upper : (p:ℝ)≤1 := by exact_mod_cast hp'
  obtain ⟨h,hh⟩ := exists_nat_gt (1/(p:ℝ))
  have cost : 1 ≤ h*(p:ℝ) := (div_le_iff₀ ppos).mp hh.le
  refine ⟨c*(1+(h:ℝ))^s,s,by positivity,?_⟩
  intro m n ℓ e hl rule bound
  let D := h*ℓ
  have dreal : (D:ℝ)=(h:ℝ)*(ℓ:ℝ) := by dsimp [D];push_cast;rfl
  have env : c*(1+(D:ℝ))^s≤c*(1+(h:ℝ))^s*(1+ℓ)^s := by
    rw [mul_assoc,← mul_pow,dreal]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by
      nlinarith only [Nat.cast_nonneg (α:=ℝ) h,Nat.cast_nonneg (α:=ℝ) ℓ]) _) hc.le
  have ep : (1-(p:ℝ))^(D+1) ≤ Real.exp (-(ℓ:ℝ)) := calc
    _ ≤ (Real.exp (-(p:ℝ)))^(D+1) := pow_le_pow_left₀ (sub_nonneg.mpr upper) (by linarith [Real.add_one_le_exp (-(p:ℝ))]) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast; rw [dreal]
      nlinarith only [mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α:=ℝ) ℓ),ppos]
  apply le_trans _ ((remaining_max_degree_tail e p hp' D).trans (mul_le_mul_of_nonneg_left ep (Nat.cast_nonneg _)))
  apply product_mono
  intro z
  split_ifs with bad hub <;> try norm_num
  obtain ⟨v,hv⟩ := bad
  have per := growth (remaining e z) D (fun w => le_of_not_gt (fun hw => hub ⟨w,hw⟩)) (rule z) (bound z) v
  exact False.elim (not_lt_of_ge (per.trans env) hv)

end MatchingPTAS.EndpointSample
