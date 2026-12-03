import MatchingPTAS.PriceProgress
import Mathlib.Tactic.FieldSimp

/-! Quadratic growth of the regularized matching dual on the coordinate box.
The last theorem applies the new-edge bound directly at a constrained minimizer. -/
namespace MatchingPTAS.Price

variable {n : ℕ}

private def mix (t : ℝ) (y z : Fin n → ℝ) (v : Fin n) : ℝ := (1-t)*y v + t*z v

private theorem penalty_mix (w : Edge n → ℝ) (e : Edge n) (y z : Fin n → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    deficit w (mix t y z) e ^ 2 ≤ (1-t)*deficit w y e ^ 2 + t*deficit w z e ^ 2 := by
  have ha : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have lo (p : Fin n → ℝ) : 0 ≤ deficit w p e := le_max_right _ _
  have raw (p : Fin n → ℝ) : w e-p e.lo-p e.hi ≤ deficit w p e := le_max_left _ _
  have h : deficit w (mix t y z) e ≤ (1-t)*deficit w y e + t*deficit w z e := by
    apply max_le
    · calc
        _ = (1-t)*(w e-y e.lo-y e.hi) + t*(w e-z e.lo-z e.hi) := by unfold mix; ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (raw y) ha)
          (mul_le_mul_of_nonneg_left (raw z) ht)
    · exact add_nonneg (mul_nonneg ha (lo _)) (mul_nonneg ht (lo _))
  calc
    _ ≤ ((1-t)*deficit w y e + t*deficit w z e)^2 := pow_le_pow_left₀ (lo _) h 2
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg ha ht) (sq_nonneg (deficit w y e - deficit w z e))]

private theorem objective_mix (B : Finset (Edge n)) (w : Edge n → ℝ)
    (m k : ℝ) (hk : 0 ≤ k) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (y z : Fin n → ℝ) :
    objective B w m k (mix t y z) ≤ (1-t)*objective B w m k y + t*objective B w m k z
      - t*(1-t)*(m/2 * ∑ v, (z v-y v)^2) := by
  have vert (v : Fin n) :
      mix t y z v + m/2 * (mix t y z v)^2 =
      (1-t)*(y v + m/2*(y v)^2) + t*(z v + m/2*(z v)^2)
      - (t*(1-t)*(m/2))*(z v-y v)^2 := by unfold mix; ring
  have edge (e : Edge n) (_he : e ∈ B) :
      k/2 * deficit w (mix t y z) e ^ 2 ≤
      (1-t)*(k/2*deficit w y e^2) + t*(k/2*deficit w z e^2) := by
    have h := mul_le_mul_of_nonneg_left (penalty_mix w e y z t ht ht') (by positivity : 0 ≤ k/2)
    linarith only [h]
  have hp := Finset.sum_le_sum edge
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hp
  unfold objective
  simp only [vert, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [hp]

def InBox (W : ℝ) (y : Fin n → ℝ) : Prop := ∀ v, 0 ≤ y v ∧ y v ≤ W

private theorem mix_in_box {W t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {y z : Fin n → ℝ} (hy : InBox W y) (hz : InBox W z) : InBox W (mix t y z) := by
  intro v
  have ha := sub_nonneg.mpr ht'
  refine ⟨add_nonneg (mul_nonneg ha (hy v).1) (mul_nonneg ht (hz v).1), ?_⟩
  calc
    _ ≤ (1-t)*W+t*W := add_le_add (mul_le_mul_of_nonneg_left (hy v).2 ha)
      (mul_le_mul_of_nonneg_left (hz v).2 ht)
    _ = W := by ring

theorem quadratic_growth (B : Finset (Edge n)) (w : Edge n → ℝ) (m k W : ℝ)
    (hk : 0 ≤ k) (y z : Fin n → ℝ) (hy : InBox W y) (hz : InBox W z)
    (hmin : ∀ p, InBox W p → objective B w m k y ≤ objective B w m k p) :
    objective B w m k y + m/2 * ∑ v, (z v-y v)^2 ≤ objective B w m k z := by
  let Q := m/2 * ∑ v, (z v-y v)^2
  let A := objective B w m k z - objective B w m k y
  change objective B w m k y + Q ≤ objective B w m k z
  suffices Q ≤ A by dsimp [A] at this; linarith
  have hA : 0 ≤ A := sub_nonneg.mpr (hmin z hz)
  by_contra! h
  have hQ : 0 < Q := lt_of_le_of_lt hA h
  let t := (Q-A)/(2*Q)
  have ht : 0 < t := div_pos (sub_pos.mpr h) (by positivity)
  have ht' : t ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*Q)).mpr
    linarith
  have hmix := (hmin _ (mix_in_box ht.le ht' hy hz)).trans
    (objective_mix B w m k hk t ht.le ht' y z)
  change _ ≤ _ + _ - t*(1-t)*Q at hmix
  have he : 0 ≤ t*(A-(1-t)*Q) := by dsimp [A]; linarith only [hmix]
  have hb := nonneg_of_mul_nonneg_right he ht
  have htQ : t*Q = (Q-A)/2 := by dsimp [t]; field_simp
  linarith

theorem progress_at_minimizer (B N : Finset (Edge n)) (w : Edge n → ℝ)
    (y z : Fin n → ℝ) (m k W τ : ℝ) (hm : 0 ≤ m) (hk : m ≤ 2*k) (hτ : 0 < τ)
    (hy : InBox W y) (hz : InBox W z) (hN : IsMatching N) (fresh : Disjoint B N)
    (hmin : ∀ p, InBox W p → objective B w m k y ≤ objective B w m k p)
    (bad : ∀ e ∈ N, 2*τ ≤ deficit w y e) :
    objective B w m k y + N.card*(m*τ^2/4) ≤ objective (B ∪ N) w m k z := by
  exact matching_progress B N w y z m k τ hm hk hτ hN fresh bad
    (quadratic_growth B w m k W (by linarith) y z hy hz hmin)

end MatchingPTAS.Price
