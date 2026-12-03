import MatchingPTAS.Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Progress in the regularized matching dual when a matching of violated edges is added. -/
namespace MatchingPTAS.Price

variable {n : ℕ}

def deficit (w : Edge n → ℝ) (y : Fin n → ℝ) (e : Edge n) : ℝ :=
  max (w e - y e.lo - y e.hi) 0

noncomputable def objective (B : Finset (Edge n)) (w : Edge n → ℝ) (m k : ℝ) (y : Fin n → ℝ) : ℝ :=
  (∑ v, (y v + m / 2 * (y v)^2)) + ∑ e ∈ B, k / 2 * (deficit w y e)^2

theorem sum_endpoints_le (N : Finset (Edge n)) (hN : IsMatching N)
    (f : Fin n → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ e ∈ N, (f e.lo + f e.hi)) ≤ ∑ v, f v := by
  let ends := fun e : Edge n => ({e.lo, e.hi} : Finset (Fin n))
  have hd : Set.PairwiseDisjoint (↑N) ends := by
    intro e he g hg hne
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact hne (hN v e he g hg (by simpa [ends, Edge.Incident] using hv)
      (by simpa [ends, Edge.Incident] using hv'))
  calc
    _ = ∑ e ∈ N, ∑ v ∈ ends e, f v := by
      apply Finset.sum_congr rfl
      intro e _
      simp [ends, Finset.sum_pair e.lt.ne]
    _ = ∑ v ∈ N.biUnion ends, f v := (Finset.sum_biUnion hd).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hf v)

/-- Moving two prices enough to cover a violated edge incurs a quadratic price
cost. If they move less, the new edge itself contributes the penalty. -/
theorem edge_progress (d a b m k τ : ℝ) (hm : 0 ≤ m) (hk : m ≤ 2*k)
    (hτ : 0 ≤ τ) (hd : 2*τ ≤ d) :
    m*τ^2/4 ≤ m/2*(a^2+b^2) + k/2*(max (d-a-b) 0)^2 := by
  have hk0 : 0 ≤ k := by linarith
  by_cases h : τ ≤ a+b
  · have hs : τ^2 ≤ (a+b)^2 := by nlinarith [sq_nonneg (a+b-τ), mul_nonneg hτ (sub_nonneg.mpr h)]
    have hab : τ^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
    have := mul_nonneg hm (sub_nonneg.mpr hab)
    have hp : 0 ≤ k*(max (d-a-b) 0)^2 := by positivity
    nlinarith
  · have hlow : τ ≤ max (d-a-b) 0 := by linarith [le_max_left (d-a-b) 0]
    have hs : τ^2 ≤ (max (d-a-b) 0)^2 := by
      nlinarith [sq_nonneg ((max (d-a-b) 0)-τ), mul_nonneg hτ (sub_nonneg.mpr hlow)]
    have := mul_nonneg hk0 (sub_nonneg.mpr hs)
    have := mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg τ)
    have hp : 0 ≤ m*(a^2+b^2) := by positivity
    nlinarith

/-- The progress bound for a disjoint matching of genuinely new edges. The
quadratic growth condition refers only to the old objective at the new prices. -/
theorem matching_progress (B N : Finset (Edge n)) (w : Edge n → ℝ)
    (y z : Fin n → ℝ) (m k τ : ℝ) (hm : 0 ≤ m) (hk : m ≤ 2*k) (hτ : 0 < τ)
    (hN : IsMatching N) (fresh : Disjoint B N)
    (bad : ∀ e ∈ N, 2*τ ≤ deficit w y e)
    (growth : objective B w m k y + m/2 * ∑ v, (z v-y v)^2 ≤ objective B w m k z) :
    objective B w m k y + N.card*(m*τ^2/4) ≤ objective (B ∪ N) w m k z := by
  let Δ := fun v => z v - y v
  have each (e) (he : e ∈ N) :
      m*τ^2/4 ≤ m/2*((Δ e.lo)^2+(Δ e.hi)^2) + k/2*(deficit w z e)^2 := by
    have h := bad e he
    have raw : 2*τ ≤ w e-y e.lo-y e.hi := by
      unfold deficit at h
      rcases le_max_iff.mp h with h | h
      · exact h
      · linarith
    have eq : w e-y e.lo-y e.hi-Δ e.lo-Δ e.hi = w e-z e.lo-z e.hi := by dsimp [Δ]; ring
    simpa only [eq, deficit] using edge_progress _ (Δ e.lo) (Δ e.hi) _ _ _ hm hk hτ.le raw
  have hs := Finset.sum_le_sum each
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hb := sum_endpoints_le N hN (fun v => (Δ v)^2) (fun v => sq_nonneg _)
  have hp := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ m/2)
  have hu : objective (B ∪ N) w m k z =
      objective B w m k z + ∑ e ∈ N, k/2*(deficit w z e)^2 := by
    simp only [objective, Finset.sum_union fresh, add_assoc]
  rw [hu]
  dsimp [Δ] at hp hs
  linarith

end MatchingPTAS.Price
