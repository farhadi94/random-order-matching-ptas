import MatchingPTAS.PriceRound

/-! Constants and the local iteration count for the weighted bipartite
inner round. The gain and vertex-change tolerance are fixed before the
degree bound, and the iteration count is fixed before the graph. -/
namespace MatchingPTAS.PriceRound
open Finset MatchingPTAS.Price RoundData
variable {n : ℕ}

noncomputable def gridFraction (W : ℕ) (τ : ℝ) : ℝ := 16*τ/(W*(testCount W τ:ℝ))
noncomputable def roundGain (W : ℕ) (τ β : ℝ) : ℝ :=
  (4*τ/W)*τ^2*β*gridFraction W τ/8
noncomputable def tolerance (W : ℕ) (τ β : ℝ) : ℝ :=
  min (τ/W) (min (β*gridFraction W τ/4)
    ((roundGain W τ β/2)/(2*((W:ℝ)+(4*τ/W)/2*(W:ℝ)^2))))

private theorem mu_positive (W : ℕ) (hW : 0 < W) (τ : ℝ) (hτ : 0 < τ) :
    0 < gridFraction W τ := by
  have hT : 0 < (testCount W τ:ℝ) := by exact_mod_cast testCount_pos W τ
  unfold gridFraction
  positivity

theorem round_constants_pos (W : ℕ) (hW : 0 < W) (τ β : ℝ) (hτ : 0 < τ) (hb : 0 < β) :
    0 < roundGain W τ β ∧ 0 < tolerance W τ β := by
  have h := mu_positive W hW τ hτ
  have hg : 0 < roundGain W τ β := by unfold roundGain; positivity
  refine ⟨hg,?_⟩
  unfold tolerance
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- For a prescribed accuracy 32τ the gain and the required changed-vertex
tolerance depend only on τ, β and the weight bound. For any subsequent degree
bound there is a uniform finite radius. On the sampling success event and
with at most τ times the optimum in missed comparison labels, the physical
new graph gains the asserted amount whenever the old graph is deficient. -/
theorem local_progress (W : ℕ) (hW : 0 < W) (τ β : ℝ) (hτ : 0 < τ)
    (hτ' : τ ≤ 1/32) (hb : 0 < β) (degree : ℕ) :
    let m := 4*τ/W
    let k := 1/τ
    let s := 1/(m+k*degree)
    ∃ T : ℕ, ∀ {n : ℕ} (a : RoundData n), a.W=W →
      (∀ v, (incidentEdges a.view v).card ≤ degree) →
      ∀ Q, Feasible (select a.G a.F a.side) Q →
      mass a.w Q ≤ mass a.w (Q ∩ (a.K ∪ a.J))+τ*a.omega →
      (a.Y.card:ℝ) ≤ tolerance W τ β*a.omega →
      a.Capture τ β (priceIterates a.view a.wr W s m k T) →
      opt a.old a.w + 32*τ*a.omega ≤ mass a.w Q →
      potential a.old a.wr m k W (by positivity) + (roundGain W τ β/2)*a.omega ≤
        potential a.newGraph a.wr m k W (by positivity) := by
  let m := 4*τ/W
  let k := 1/τ
  let s := 1/(m+k*degree)
  have hWr : 0 < (W:ℝ) := by exact_mod_cast hW
  have hW1 : 1 ≤ (W:ℝ) := by exact_mod_cast hW
  have hm : 0 < m := by dsimp [m]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hmW : m*W = 4*τ := by dsimp [m]; field_simp
  have hreg : m*W/2 ≤ 2*τ := by rw [hmW]; linarith
  have hcap : (1+m*W)/k < 8*τ := by
    rw [hmW]; dsimp [k]
    rw [div_div_eq_mul_div,div_one]
    nlinarith only [hτ,mul_le_mul_of_nonneg_right hτ' hτ.le]
  have hsmall : m ≤ 4*τ := by
    dsimp [m]
    apply (div_le_iff₀ hWr).mpr
    simpa using mul_le_mul_of_nonneg_left hW1 (by positivity : 0 ≤ 4*τ)
  have hmk : m ≤ 2*k := by
    dsimp [k]
    rw [← mul_div_assoc, mul_one,le_div_iff₀ hτ]
    nlinarith only [mul_le_mul_of_nonneg_right hsmall hτ.le,
      mul_le_mul_of_nonneg_right hτ' hτ.le,hτ']
  obtain ⟨T,hT⟩ := uniform_price_iterations degree W m k τ hWr.le hm hk.le hτ
  refine ⟨T,?_⟩
  intro n a heq hd Q hQ hmiss hy hsample hgap
  have hP : 0 < (a.W:ℝ) := by exact_mod_cast a.positive
  have hω := a.omega_nonneg
  have hμ : a.mu τ = gridFraction W τ := by unfold RoundData.mu gridFraction; rw [heq]
  have hg : a.gain τ m β = roundGain W τ β := by unfold RoundData.gain roundGain; rw [hμ]
  have hfee : 0 < 2*((W:ℝ)+m/2*(W:ℝ)^2) := by positivity
  have htol₁ : tolerance W τ β ≤ τ/W := min_le_left _ _
  have htol₂ : tolerance W τ β ≤ β*gridFraction W τ/4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have htol₃ : tolerance W τ β ≤ (roundGain W τ β/2)/(2*((W:ℝ)+m/2*(W:ℝ)^2)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hlost : a.W*(a.Y.card:ℝ) ≤ τ*a.omega := by
    rw [heq]
    have hx := (le_div_iff₀ hWr).mp htol₁
    have h₁ := mul_le_mul_of_nonneg_left hy hWr.le
    have h₂ := mul_le_mul_of_nonneg_right hx hω
    linarith only [h₁,h₂]
  have hsize : (a.Y.card:ℝ) ≤ (β*a.mu τ/4)*a.omega := by
    rw [hμ]
    exact hy.trans (mul_le_mul_of_nonneg_right htol₂ hω)
  have hcharge : 2*a.Y.card*((a.W:ℝ)+m/2*(a.W:ℝ)^2) ≤ (a.gain τ m β/2)*a.omega := by
    rw [hg,heq]
    have h₁ := mul_le_mul_of_nonneg_right hy hfee.le
    have h₂ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hfee).mp htol₃) hω
    linarith only [h₁,h₂]
  let z := priceIterates a.view a.wr W s m k T
  have hz : InBox a.W z := by rw [heq]; exact iterate_box _ _ _ _ _ _ hWr.le _
  have hc : ∀ v, |z v - a.y m k v| ≤ τ := by
    intro v
    unfold RoundData.y
    simp only [heq]
    exact (hT a.view a.wr hd v).le
  have hs' : (1+m*a.W)/k < 8*τ := by rwa [heq]
  have hr' : m*a.W/2 ≤ 2*τ := by rwa [heq]
  have H := a.step τ m k β hτ hm.le hk hmk hb.le hs' hr' z hz hc Q hQ hmiss hlost hsize
    hcharge hsample hgap
  rw [hg] at H
  simpa only [heq] using H

end MatchingPTAS.PriceRound
