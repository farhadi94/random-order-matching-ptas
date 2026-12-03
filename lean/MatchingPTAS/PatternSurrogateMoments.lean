import MatchingPTAS.PatternAccurate
import MatchingPTAS.PatternScoreGrowth
import MatchingPTAS.PatternScoreIsolate
import MatchingPTAS.PatternMoment
import MatchingPTAS.EligibilityError

/-! Second moments of the error after discarding accepted roots with a small
surrogate value. Isolated roots have zero error under this operation. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open LocalPatterns Concentration Finset
open scoped NNReal

def eligibleCore (P : Polynomial ℚ) (r d : ℕ) (H : Finset (Edge n)) (rule : Fin n → Finset (Edge n) → ℚ) :=
  Eligibility.core (univ.filter (fun v => answer r d H v (rule v) = 1)) (fun v => score P r d H v (rule v))

theorem surrogate_l2_tail (P : Polynomial ℚ) (r d : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p≤1) :
    ∃ (C c : ℝ) (s : ℕ), 0≤C ∧ 0<c ∧ ∀ {n m : ℕ} (edge : Fin m → Edge n) (_ : 0<m)
      (rule : (Fin m → Bool) → Fin n → Finset (Edge n) → ℚ) (_ : ∀ z v Q, rule z v Q=0 ∨ rule z v Q=1)
      (K : ℕ) (t : ℝ) (_ : 0≤t),
      productMean (fun _ : Fin m => sampleCoin p hp') (fun z =>
        let H := remaining edge z
        let χ := Eligibility.indicator (eligibleCore P r d H (rule z))
        if 2*m*C+t ≤ ∑ v, (score P r d H v (rule z v) - χ v)^2 then 1 else 0) ≤
        Real.exp (-2*t^2/(m*(2*(c*(1+K)^s))^2)) + n*(1-(p:ℝ))^(K+1) := by
  classical
  let R := r+2
  let L := (1+2*d)^r*d
  obtain ⟨G,pG,hG,growth⟩ := rawScore_growth P r L
  let F := fun k => ((G k)^2+1)^2
  let mult := fun k : ℕ => (1+2*(k:ℝ))^R
  have polyM : PolynomialBound mult := ((PolynomialBound.const 1).add
    ((PolynomialBound.const 2).mul PolynomialBound.argument)).pow R
  have polyF : PolynomialBound F := ((pG.pow 2).add (PolynomialBound.const 1)).pow 2
  have both := polyM.mul polyF
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp
  obtain ⟨C,hC,tail⟩ := both.survival (a:=0) hpR (by exact_mod_cast hp')
  obtain ⟨c,s,hc,cap⟩ := both
  refine ⟨C,c+1,s,hC,by linarith,?_⟩
  intro n m edge hm rule binary K t ht
  let qty := fun z v => (score P r d (remaining edge z) v (rule z v) -
    Eligibility.indicator (eligibleCore P r d (remaining edge z) (rule z)) v)^2
  have zero z v (hv : v ∉ active edge z) : qty z v=0 := by
    have hi := isolate_score v r L d P (rule z v) (fun e he ev => hv (ends_active he ev))
    have hscore : score P r d (remaining edge z) v (rule z v) = (rule z v ∅ : ℝ)^2 := by
      unfold score; rw [hi.1]
    have ha : answer r d (remaining edge z) v (rule z v) = (rule z v ∅ : ℝ) := by
      exact congrArg (fun x : ℚ => (x:ℝ)) hi.2
    rcases binary z v ∅ with h|h <;>
      norm_num [qty,Eligibility.indicator,eligibleCore,Eligibility.core,hscore,ha,h]
  apply rooted_quantity_tail edge p hp' R K F qty C ((c+1)*(1+K)^s) t hm (by positivity) ht hC
    (fun k => sq_nonneg _) zero
  · intro z v _ k degrees size
    let H := remaining edge z
    have h := growth H v (rule z v) (fun Q => (binary z v Q).elim (fun h => by simp [h]) (fun h => by simp [h])) k
      (fun u hu => (incident_remaining_bound edge z u).trans (degrees u hu)) size
    have absScore : |score P r d H v (rule z v)| ≤ (G k)^2 := by
      unfold score
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have one : |Eligibility.indicator (eligibleCore P r d H (rule z)) v| ≤ 1 := by
      unfold Eligibility.indicator; split <;> norm_num
    have zabs := (abs_sub _ _).trans (add_le_add absScore one)
    exact (le_of_eq (sq_abs _).symm).trans (pow_le_pow_left₀ (abs_nonneg _) zabs 2)
  · intro k hk _
    have he := (le_abs_self (mult k*F k)).trans (cap k)
    exact he.trans (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_left hk 1) _) (by positivity) (by linarith))
  · intro k _
    simpa [abs_of_nonneg (show 0≤mult k*F k by dsimp [mult,F]; positivity),mult] using tail k

end MatchingPTAS.EndpointSample
