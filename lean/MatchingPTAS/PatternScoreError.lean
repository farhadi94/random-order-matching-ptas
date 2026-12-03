import MatchingPTAS.PatternScoreLocality
import MatchingPTAS.PatternError
import MatchingPTAS.SamplingPatternGeometry

/-! Deterministic approximation of a single rooted answer. Only supports
inside the rooted view can contribute, even when the ambient graph is dense. -/
namespace MatchingPTAS.LocalPatterns

open Finset
variable {n : ℕ}

private theorem sum_support_bound {ι : Type*} [DecidableEq ι] {A B : Finset ι} (sub : B ⊆ A)
    (F : ι → ℝ) (M : ℝ) (support : ∀ i ∈ A, i ∉ B → F i = 0)
    (bound : ∀ i ∈ B, |F i| ≤ M) : |∑ i ∈ A, F i| ≤ B.card*M := by
  rw [← Finset.sum_subset sub support]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s:=B) (g:=fun _ => M) bound

theorem rational_eval (P : Polynomial ℚ) (k : ℕ) :
    ((P.eval (k:ℚ) : ℚ) : ℝ) = P.eval₂ (Rat.castHom ℝ) (k:ℝ) := by
  rw [← Polynomial.eval_map, Polynomial.eval_natCast_map]
  rfl

theorem root_approximation (d r : ℕ) {a ξ : ℝ} (ha : 0<a) (hξ : 0<ξ) (hξ1 : ξ ≤ 1) :
    ∃ P : Polynomial ℚ, ∀ {n : ℕ} (H : Finset (Edge n)) (v : Fin n)
      (rule : Finset (Edge n) → ℚ) (_ : ∀ Q, |rule Q| ≤ 1) (k : ℕ),
      (∀ w ∈ ball H v (r+1), (incident H w).card ≤ k) →
      let K := (1+2*d)^r*d
      let U := view H v (r+1)
      let f := fun S => rule (view S v r)
      |(rawScore P f K H : ℝ) - (f (trim H d) : ℝ)| ≤
        ((Concentration.smallSupports U K).card : ℝ) * (2:ℝ)^K *
          (ξ*3^(2*K)*Real.exp ((2*K:ℕ)*(a*k))) := by
  classical
  obtain ⟨P,hP⟩ := cutoff_product_approximation d ha hξ hξ1
  refine ⟨P,fun {n} H v rule hrule k hdeg => ?_⟩
  intro K U f
  let A := Concentration.smallSupports H K
  let B := Concentration.smallSupports U K
  let c := fun (Q : Finset (Edge n)) => (coeff f Q : ℝ)
  let p := fun w => P.eval₂ (Rat.castHom ℝ) ((incident H w).card : ℝ)
  let b := fun w => if (incident H w).card ≤ d then (1:ℝ) else 0
  let F := fun Q => c Q * ((∏ w ∈ coveredVertices Q, p w) - ∏ w ∈ coveredVertices Q, b w)
  have eqv : (rawScore P f K H : ℝ) - (f (trim H d) : ℝ) = ∑ Q ∈ A, F Q := by
    rw [show f (trim H d) = _ from trimmed_expansion H v r d rule]
    unfold rawScore
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro Q _
    simp only [F,c,p,b,f,mul_sub,apply_ite Rat.cast, Rat.cast_one,Rat.cast_zero,rational_eval]
  rw [eqv, mul_assoc]
  apply sum_support_bound (A:=A) (B:=B)
  · intro Q hQ
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hQ
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp hq).trans (Finset.filter_subset _ _)),hk⟩
  · intro Q hA hB
    have zero : coeff f Q = 0 := by
      by_contra hn
      obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hA
      have sub := Finset.mem_powerset.mp hq
      apply hB
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,hk⟩
      intro e he
      obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp (coeff_support_view Q v r rule hn he)
      exact Finset.mem_filter.mpr ⟨sub he, ball_sub sub _ _ hl, ball_sub sub _ _ hr⟩
    simp [F,c,zero]
  · intro Q hQ
    by_cases hz : coeff f Q = 0
    · simp [F,c,hz]; positivity
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hQ
    have sub := Finset.mem_powerset.mp hq
    have vertices (w) (hw : w ∈ coveredVertices Q) : (incident H w).card ≤ k := by
      obtain ⟨e,he,ew⟩ := mem_coveredVertices.mp hw
      obtain ⟨_,hl,hh⟩ := Finset.mem_filter.mp (sub he)
      exact hdeg w (ew.elim (fun h => h ▸ hl) (fun h => h ▸ hh))
    have cc : |c Q| ≤ (2:ℝ)^K := by
      have rat := (abs_coeff Q f (fun T _ => hrule (view T v r))).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hk)
      dsimp [c]
      exact_mod_cast rat
    have size : (coveredVertices Q).card ≤ 2*K := (card_coveredVertices_le _).trans (Nat.mul_le_mul_left _ hk)
    have hh := hP (coveredVertices Q) (fun w => (incident H w).card) k vertices
    have hs : |(∏ w ∈ coveredVertices Q, p w) - ∏ w ∈ coveredVertices Q, b w| ≤
        ξ*3^(2*K)*Real.exp ((2*K:ℕ)*(a*k)) := by
      refine hh.trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) size) hξ.le
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity))
    exact (abs_mul _ _).le.trans (mul_le_mul cc hs (abs_nonneg _) (by positivity))

end MatchingPTAS.LocalPatterns
