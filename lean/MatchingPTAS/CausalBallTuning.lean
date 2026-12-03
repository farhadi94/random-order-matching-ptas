import MatchingPTAS.CausalCallCensor
import MatchingPTAS.ReferenceSample

/-! An outer marker fixes one ball-moment constant before the inner cutoffs
are chosen. The probability estimate also covers an empty incoming archive. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset LocalPatterns Concentration EndpointSample PriceRound
open scoped NNReal Classical

def ballCost {n : ℕ} (G : Finset (Edge n)) (R : ℕ) : ℝ :=
  ((∑v, ((ball G v R).card-1)^2 : ℕ) : ℝ)

theorem outer_moment (R : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p≤1) (F : ℝ) (hF : 0<F) :
    ∃(C b : ℝ)(s : ℕ),0<C ∧ 0<b ∧ ∀ {n m ℓ : ℕ} (e : Fin m→Edge n) (r : ℝ),
    0<ℓ → (m:ℝ)≤F*r → b*(1+ℓ)^s≤r →
    productMean (fun _ => sampleCoin p hp') (fun z =>
      if C*r<ballCost (clear (coveredVertices (hits e z)) (univ.image e)) R then 1 else 0)
      ≤ (1+2*n)*Real.exp (-(ℓ:ℝ)) := by
  obtain ⟨h,C,b,s,hC,hb,tail⟩:=moment_on_rank (R+2*R) p hp hp' hF
  refine ⟨C,b,s,hC,hb,?_⟩
  intro n m ℓ e r hl sparse gate
  simp only [after_hits]
  by_cases hm : 0<m
  · apply le_trans _ (tail e hm hl sparse gate)
    apply product_mono
    intro z
    dsimp only
    have charge : ballCost (remaining e z) R≤∑ v∈active e z,((1+2*(incidentLabels e v).card:ℕ):ℝ)^(R+2*R) := by
      unfold ballCost
      exact_mod_cast squared_balls e z R
    by_cases bad : C*r<ballCost (remaining e z) R
    · rw [if_pos bad,if_pos (Or.inr (bad.le.trans charge))]
    · rw [if_neg bad];split <;> norm_num
  · have zero : m=0 := by omega
    subst m
    have rp : 0<r := lt_of_lt_of_le (by positivity : 0<b*(1+(ℓ:ℝ))^s) gate
    have cost (z : Fin 0→Bool) : ballCost (remaining e z) R=0 := by
      have sum:=squared_balls e z R
      simp [active,coveredVertices] at sum
      simp [ballCost,sum]
    simp only [cost,not_lt_of_ge (mul_nonneg hC.le rp.le),if_false,productMean_explicit,mul_zero,sum_const_zero]
    positivity

end MatchingPTAS.CausalCall
