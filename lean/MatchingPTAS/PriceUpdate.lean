import MatchingPTAS.PriceProgress
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Group.Abs

/-! The local projected price update is a contraction in the supremum norm.
The finite neighbor set can be instantiated with the neighbors of any vertex of the
trimmed bipartite graph. -/
namespace MatchingPTAS.Price
variable {ι : Type*}

private theorem hinge_slope (a b : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ max a 0 - max b 0 = c*(a-b) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · exact ⟨1, by norm_num, le_rfl, by simp [max_eq_left ha, max_eq_left hb]⟩
  · have hpos : 0 < a-b := by linarith
    refine ⟨a/(a-b), div_nonneg ha hpos.le, (div_le_one hpos).mpr (by linarith), ?_⟩
    rw [max_eq_left ha, max_eq_right (by linarith : b ≤ 0), div_mul_cancel₀ _ hpos.ne']
    ring
  · have hpos : 0 < b-a := by linarith
    refine ⟨b/(b-a), div_nonneg hb hpos.le, (div_le_one hpos).mpr (by linarith), ?_⟩
    rw [max_eq_right (by linarith : a ≤ 0), max_eq_left hb]
    field_simp
    ring
  · exact ⟨0, le_rfl, by norm_num, by simp [max_eq_right (by linarith : a ≤ 0),
       max_eq_right (by linarith : b ≤ 0)]⟩

private def rawUpdate (s m k : ℝ) (neighbors : Finset ι) (w : ι → ℝ)
    (y : ℝ) (u : ι → ℝ) : ℝ :=
  y - s*(1 + m*y - k*∑ i ∈ neighbors, max (w i-y-u i) 0)

def projectedUpdate (W s m k : ℝ) (neighbors : Finset ι) (w : ι → ℝ)
    (y : ℝ) (u : ι → ℝ) : ℝ := min W (max (rawUpdate s m k neighbors w y u) 0)

/-- If all old prices differ by at most D and the step respects the degree bound,
the new price differs by at most (1−sm)D. -/
theorem update_contraction (W s m k D : ℝ) (N : Finset ι) (w : ι → ℝ)
    (y z : ℝ) (u v : ι → ℝ) (hs : 0 ≤ s) (hk : 0 ≤ k)
    (step : s*(m+k*N.card) ≤ 1) (center : |y-z| ≤ D)
    (neighbors : ∀ i ∈ N, |u i-v i| ≤ D) :
    |projectedUpdate W s m k N w y u - projectedUpdate W s m k N w z v| ≤ (1-s*m)*D := by
  choose c hc0 hc1 hc using fun i => hinge_slope (w i-y-u i) (w i-z-v i)
  let C := ∑ i ∈ N, c i
  have hC : C ≤ N.card := calc
    C ≤ ∑ _i ∈ N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hc1 i)
    _ = _ := by simp
  have hdiag : 0 ≤ 1-s*(m+k*C) := by
    have := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hC hk) m) hs
    linarith
  let A := fun i => u i-v i
  have dsum :
      (∑ i ∈ N, max (w i-y-u i) 0) - (∑ i ∈ N, max (w i-z-v i) 0)
      = -C*(y-z) - ∑ i ∈ N, c i*A i := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ i ∈ N, (-(c i*(y-z)) - c i*A i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hc i]
        dsimp [A]
        ring
      _ = _ := by simp [C, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
  let P := rawUpdate s m k N w y u
  let Q := rawUpdate s m k N w z v
  have diff : P-Q = (1-s*(m+k*C))*(y-z) - s*k*∑ i ∈ N, c i*A i := by
    dsimp [P,Q,rawUpdate]
    linear_combination s*k*dsum
  have bounds : |∑ i ∈ N, c i*A i| ≤ C*D := calc
    _ ≤ ∑ i ∈ N, |c i*A i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ N, c i*D := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hc0 i)]
      exact mul_le_mul_of_nonneg_left (neighbors i hi) (hc0 i)
    _ = _ := (Finset.sum_mul _ _ _).symm
  have hr : |P-Q| ≤ (1-s*m)*D := by
    rw [diff]
    calc
      _ ≤ |(1-s*(m+k*C))*(y-z)| + |s*k*∑ i ∈ N, c i*A i| := abs_sub _ _
      _ ≤ (1-s*(m+k*C))*D + (s*k)*(C*D) := by
        rw [abs_mul, abs_of_nonneg hdiag, abs_mul, abs_of_nonneg (mul_nonneg hs hk)]
        exact add_le_add (mul_le_mul_of_nonneg_left center hdiag)
          (mul_le_mul_of_nonneg_left bounds (mul_nonneg hs hk))
      _ = _ := by ring
  have hi : |max P 0-max Q 0| ≤ |P-Q| := by
    simpa using abs_max_sub_max_le_max P 0 Q 0
  have ho : |min W (max P 0)-min W (max Q 0)| ≤ |max P 0-max Q 0| := by
    simpa using abs_min_sub_min_le_max W (max P 0) W (max Q 0)
  exact ho.trans (hi.trans hr)

end MatchingPTAS.Price
