import MatchingPTAS.PolynomialBound
import MatchingPTAS.PatternCharge
import MatchingPTAS.PatternScoreError

/-! A second, polynomial bound on the magnitude of the score on a physical
view. This bound controls the sensitivity at the logarithmic truncation. -/
namespace MatchingPTAS.LocalPatterns
open Finset

theorem rawScore_growth (P : Polynomial ℚ) (r K : ℕ) :
    ∃ F : ℕ → ℝ, PolynomialBound F ∧ (∀ k, 0 ≤ F k) ∧
      ∀ {n : ℕ} (H : Finset (Edge n)) (v : Fin n) (rule : Finset (Edge n) → ℚ)
        (_ : ∀ Q, |rule Q| ≤ 1) (k : ℕ),
        (∀ w ∈ ball H v (r+2), (incident H w).card ≤ k) →
        (ball H v (r+2)).card ≤ (1+2*k)^(r+2) →
        |((rawScore P (fun T => rule (view T v r)) K H : ℚ) : ℝ)| ≤ F k := by
  classical
  obtain ⟨c,s,hc,growth⟩ := polynomial_growth P
  let count := fun k : ℕ => ((K:ℝ)+1)*(1+((1+2*(k:ℝ))^(r+2))^2)^K
  let D := fun k : ℕ => 1+c*(1+(k:ℝ))^s
  let F := fun k => count k * ((2:ℝ)^K * (D k)^(2*K))
  have hd : PolynomialBound D := (PolynomialBound.const 1).add
    ((PolynomialBound.const c).mul (((PolynomialBound.const 1).add PolynomialBound.argument).pow s))
  refine ⟨F,(PolynomialBound.local_count (r+2) K).mul ((PolynomialBound.const _).mul (hd.pow _)),
    fun k => by dsimp [F,count,D]; positivity, ?_⟩
  intro n H v rule hrule k hdeg hball
  let U := view H v (r+2)
  let A := Concentration.smallSupports U K
  let f := fun T => rule (view T v r)
  have useView := rawScore_locality H v r K P rule
  rw [← useView]
  change |((rawScore P f K U : ℚ) : ℝ)| ≤ _
  have hcard : (A.card:ℝ) ≤ count k := by
    dsimp [count,A,U]
    exact_mod_cast local_support_count H v (r+2) K k hball
  have hD : 1 ≤ D k := by dsimp [D]; linarith [mul_nonneg hc (show 0≤(1+(k:ℝ))^s by positivity)]
  have hterm (Q) (hQ : Q ∈ A) :
      |((coeff f Q * ∏ w ∈ coveredVertices Q, P.eval ((incident U w).card:ℚ) : ℚ):ℝ)| ≤
        (2:ℝ)^K*(D k)^(2*K) := by
    obtain ⟨sub,small⟩ := Finset.mem_filter.mp hQ
    have hcoef : |(coeff f Q : ℝ)| ≤ (2:ℝ)^K := by
      exact_mod_cast (abs_coeff Q f (fun T _ => hrule (view T v r))).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) small)
    push_cast
    rw [abs_mul,Finset.abs_prod]
    apply mul_le_mul hcoef _ (by positivity) (by positivity)
    calc
      _ ≤ ∏ _w ∈ coveredVertices Q, D k := by
        apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        intro w hw
        obtain ⟨e,he,ew⟩ := mem_coveredVertices.mp hw
        obtain ⟨_,hl,hh⟩ := Finset.mem_filter.mp (Finset.mem_powerset.mp sub he)
        have cap := hdeg w (ew.elim (fun h => h ▸ hl) (fun h => h ▸ hh))
        have mono : incident U w ⊆ incident H w := by
          intro e he
          have ⟨hin,ew⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hin).1,ew⟩
        have step := (Finset.card_le_card mono).trans cap
        rw [rational_eval]
        apply (growth _).trans
        have le : 1+((incident U w).card:ℝ) ≤ 1+k := by exact_mod_cast Nat.add_le_add_left step 1
        dsimp [D]
        linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le s) hc]
      _ ≤ _ := by
        simpa using pow_le_pow_right₀ hD ((card_coveredVertices_le Q).trans (Nat.mul_le_mul_left _ small))
  unfold rawScore
  rw [Rat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _Q ∈ A, ((2:ℝ)^K*(D k)^(2*K)) := Finset.sum_le_sum hterm
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,F]
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hD) _))

end MatchingPTAS.LocalPatterns
