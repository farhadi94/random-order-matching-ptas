import MatchingPTAS.PatternScoreLocality
import MatchingPTAS.PatternError

/-! Uniform bounds for the coefficients of the squared score. A coefficient
is computed on subgraphs of its own bounded-size support, independently of
the number of vertices or the degrees elsewhere. -/
namespace MatchingPTAS.LocalPatterns
variable {n : ℕ}
open Finset

private def polyCap (P : Polynomial ℚ) (D : ℕ) : ℚ :=
  1 + ∑ j ∈ range (D+1), |P.eval (j:ℚ)|

private theorem polyCap_ge_one (P : Polynomial ℚ) (D : ℕ) : 1 ≤ polyCap P D := by
  unfold polyCap
  have h := sum_nonneg (s:=range (D+1)) (fun j _ => abs_nonneg (P.eval (j:ℚ)))
  linarith

private theorem abs_poly_le_cap (P : Polynomial ℚ) {k D : ℕ} (hk : k ≤ D) :
    |P.eval (k:ℚ)| ≤ polyCap P D := by
  unfold polyCap
  have h := single_le_sum (f:=fun j : ℕ => |P.eval (j:ℚ)|) (fun j _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hk))
  linarith

private def cap (P : Polynomial ℚ) (K D : ℕ) : ℚ :=
  2^D * (2^K * (polyCap P D)^(2*K))

theorem rawScore_small_graph (P : Polynomial ℚ) (K D : ℕ) (H : Finset (Edge n))
    (hd : H.card ≤ D) (f : Finset (Edge n) → ℚ) (hf : ∀ T, |f T| ≤ 1) :
    |rawScore P f K H| ≤ cap P K D := by
  classical
  let A := H.powerset.filter (fun Q => Q.card ≤ K)
  have hA : A.card ≤ 2^D := (Finset.card_le_card (Finset.filter_subset _ _)).trans
    (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  have one := polyCap_ge_one P D
  have nn : 0 ≤ polyCap P D := le_trans zero_le_one one
  unfold rawScore
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _Q ∈ A, ((2:ℚ)^K * (polyCap P D)^(2*K)) := by
      apply Finset.sum_le_sum
      intro Q hQ
      have size := (Finset.mem_filter.mp hQ).2
      have vsize := (card_coveredVertices_le Q).trans (Nat.mul_le_mul_left 2 size)
      rw [abs_mul,Finset.abs_prod]
      apply mul_le_mul ((abs_coeff _ _ (fun T _ => hf T)).trans (pow_le_pow_right₀ (by norm_num) size)) _ (by positivity) (by positivity)
      calc
        _ ≤ ∏ _v ∈ coveredVertices Q, polyCap P D := Finset.prod_le_prod (fun _ _ => abs_nonneg _)
          (fun v _ => abs_poly_le_cap P ((Finset.card_le_card (Finset.filter_subset _ _)).trans hd))
        _ ≤ _ := by simpa using pow_le_pow_right₀ one vsize
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,cap]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hA

/-- Both constants are chosen before seeing the input graph. The computation
of each coefficient uses only evaluations on subgraphs of its own support. -/
theorem squared_coefficients (P : Polynomial ℚ) (K : ℕ) :
    ∃ (D : ℕ) (C : ℚ), ∀ {n : ℕ} (Q : Finset (Edge n)) (f : Finset (Edge n) → ℚ)
      (_ : ∀ T, |f T| ≤ 1),
      (D < Q.card → coeff (fun S => rawScore P f K S ^ 2) Q = 0) ∧
      |coeff (fun S => rawScore P f K S ^ 2) Q| ≤ C := by
  obtain ⟨D,hD⟩ := squaredScore_rank P K
  refine ⟨D,2^D*(cap P K D)^2,fun {n} Q f hf => ?_⟩
  have hz := (hD Q f).coeff_zero (Q:=Q) Finset.Subset.rfl
  refine ⟨hz,?_⟩
  by_cases hq : Q.card ≤ D
  · unfold coeff
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _T ∈ Q.powerset, (cap P K D)^2 := by
        apply Finset.sum_le_sum
        intro T hT
        simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) (rawScore_small_graph _ _ _ T
          ((Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hq) f hf) 2
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hq) (sq_nonneg _)
  · rw [hz (Nat.lt_of_not_ge hq),abs_zero]
    positivity

end MatchingPTAS.LocalPatterns
