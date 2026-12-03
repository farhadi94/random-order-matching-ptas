import MatchingPTAS.PatternAccurate
import MatchingPTAS.PatternScoreGrowth
import MatchingPTAS.PatternScoreIsolate
import MatchingPTAS.PatternMoment

/-! High-probability total error for the squared, nonnegative rooted score
on the endpoint-deleted original graph. The polynomial in the concentration
denominator depends only on the rule parameters and desired accuracy. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open LocalPatterns Concentration Finset
open scoped NNReal

theorem surrogate_l1_tail (r d : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p ≤ 1)
    {η : ℝ} (heta : 0<η) :
    ∃ (P : Polynomial ℚ) (c : ℝ) (s : ℕ), 0<c ∧
      ∀ {n m : ℕ} (edge : Fin m → Edge n) (_ : 0<m) (rule : (Fin m → Bool) → Fin n → Finset (Edge n) → ℚ)
        (_ : ∀ z v Q, rule z v Q=0 ∨ rule z v Q=1) (K : ℕ) (t : ℝ) (_ : 0≤t),
        productMean (fun _ : Fin m => sampleCoin p hp') (fun z =>
          if η*m+t ≤ ∑ v, |score P r d (remaining edge z) v (rule z v) - answer r d (remaining edge z) v (rule z v)|
          then 1 else 0) ≤ Real.exp (-2*t^2/(m*(2*(c*(1+K)^s))^2)) + n*(1-(p:ℝ))^(K+1) := by
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  have hpR' : (p:ℝ) ≤ 1 := by exact_mod_cast hp'
  let R := r+2
  let b := (p:ℝ)/2
  have hb : 0<b := by dsimp [b]; positivity
  obtain ⟨F,polyF,posF,accurate⟩ := score_accurate r d hb
  let mult := fun k : ℕ => (1+2*(k:ℝ))^R
  have pm : PolynomialBound mult := ((PolynomialBound.const 1).add
    ((PolynomialBound.const 2).mul PolynomialBound.argument)).pow R
  obtain ⟨C,hC,tail⟩ := (pm.mul polyF).survival (show b<(p:ℝ) by dsimp [b]; linarith) hpR'
  let ξ := min 1 (η/(2*(C+1)))
  have hξ : 0<ξ := lt_min zero_lt_one (by positivity)
  obtain ⟨P,hP⟩ := accurate hξ (min_le_left _ _)
  let L := (1+2*d)^r*d
  obtain ⟨G,polyG,posG,growth⟩ := rawScore_growth P r L
  let V := fun k => (G k)^2+1
  have pV : PolynomialBound V := (polyG.pow 2).add (PolynomialBound.const 1)
  obtain ⟨c,s,hc,cap⟩ := pm.mul pV
  refine ⟨P,c+1,s,by linarith,?_⟩
  intro n m edge hm rule binary K t ht
  let cost := fun k => min (ξ*F k*Real.exp (b*k)) (V k)
  let qty := fun z v => |score P r d (remaining edge z) v (rule z v) - answer r d (remaining edge z) v (rule z v)|
  have multpos (k) : 0 ≤ mult k := by dsimp [mult]; positivity
  have posCost (k) : 0 ≤ cost k := le_min (mul_nonneg (mul_nonneg hξ.le (posF k)) (Real.exp_pos _).le) (by dsimp [V]; positivity)
  have orig (z v) (hv : v ∉ active edge z) : qty z v = 0 := by
    have isol := isolate_score v r L d P (rule z v) (fun e he ev => hv (ends_active he ev))
    change |((rawScore P (fun T => rule z v (view T v r)) L (remaining edge z) : ℚ):ℝ)^2 -
      ((rule z v (view (trim (remaining edge z) d) v r):ℚ):ℝ)|=0
    have eq : rule z v (view (trim (remaining edge z) d) v r) = rule z v ∅ := isol.2
    rw [isol.1,eq]
    rcases binary z v ∅ with h|h <;> simp [h]
  have localBound z v (_ : v ∈ active edge z) k
      (degrees : ∀ u ∈ ball (remaining edge z) v R, (incidentLabels edge u).card ≤ k)
      (size : (ball (remaining edge z) v R).card ≤ (1+2*k)^R) : qty z v ≤ cost k := by
    let H := remaining edge z
    have deg u (hu : u ∈ ball H v R) := (incident_remaining_bound edge z u).trans (degrees u hu)
    refine le_min (hP H v _ (binary z v) k deg size) ?_
    have small (Q) : |rule z v Q| ≤ 1 := (binary z v Q).elim (fun h => by simp [h]) (fun h => by simp [h])
    have h := growth H v (rule z v) small k deg size
    have one : |answer r d H v (rule z v)| ≤ 1 := by
      unfold answer
      exact_mod_cast small _
    apply (abs_sub _ _).trans
    apply add_le_add _ one
    change |((rawScore P _ L H:ℚ):ℝ)^2| ≤ (G k)^2
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have smallCap (k : ℕ) (hk : k ≤ K) (_ : 0<k) : mult k*cost k ≤ (c+1)*(1+(K:ℝ))^s := calc
    _ ≤ mult k*V k := mul_le_mul_of_nonneg_left (min_le_right _ _) (multpos k)
    _ ≤ |mult k*V k| := le_abs_self _
    _ ≤ c*(1+k)^s := cap k
    _ ≤ _ := mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_left hk 1) _) (by positivity) (by linarith)
  have sup (k : ℕ) (_ : 0<k) : mult k*cost k*(1-(p:ℝ))^k ≤ η/2 := by
    have nn : 0 ≤ (1-(p:ℝ))^k := pow_nonneg (sub_nonneg.mpr hpR') _
    calc
      _ ≤ mult k*(ξ*F k*Real.exp (b*k))*(1-(p:ℝ))^k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (multpos k)) nn
      _ = ξ*(|mult k*F k| * Real.exp (b*k)*(1-(p:ℝ))^k) := by
        rw [abs_of_nonneg (mul_nonneg (multpos k) (posF k))]; ring
      _ ≤ ξ*C := mul_le_mul_of_nonneg_left (tail k) hξ.le
      _ ≤ _ := by
        have bound := (le_div_iff₀ (show 0<2*(C+1) by positivity)).mp (min_le_right 1 (η/(2*(C+1))))
        change min 1 _*C ≤ _
        dsimp [ξ] at hξ
        linarith
  have conclusion := rooted_quantity_tail edge p hp' R K cost qty (η/2) ((c+1)*(1+K)^s) t hm
    (by positivity) ht (by positivity) posCost orig localBound smallCap sup
  rw [show 2*(m:ℝ)*(η/2)=η*m by ring] at conclusion
  exact conclusion

end MatchingPTAS.EndpointSample
