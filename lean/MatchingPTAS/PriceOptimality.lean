import MatchingPTAS.PriceMinimum
import MatchingPTAS.PriceUpdate

/-! First-order coordinate conditions at the true box-constrained minimizer.
A quadratic upper bound proves both feasible directional conditions, including
at a zero hinge, without differentiating the projection or the maximum. -/
namespace MatchingPTAS.Price
open Finset
variable {n : ℕ}

def incidentEdges (B : Finset (Edge n)) (v : Fin n) : Finset (Edge n) :=
  B.filter (fun e => e.lo=v ∨ e.hi=v)

def otherEndpoint (v : Fin n) (e : Edge n) : Fin n := if e.lo=v then e.hi else e.lo

noncomputable def coordinateGradient (B : Finset (Edge n)) (w : Edge n → ℝ)
    (y : Fin n → ℝ) (m k : ℝ) (v : Fin n) : ℝ :=
  1+m*y v-k*∑ e ∈ incidentEdges B v, deficit w y e

private def perturb (y : Fin n → ℝ) (v : Fin n) (t : ℝ) (u : Fin n) : ℝ :=
  y u + if u=v then t else 0

private theorem perturb_box (W : ℝ) (y : Fin n → ℝ) (v : Fin n) (t : ℝ)
    (hy : InBox W y) (hl : 0 ≤ y v+t) (hu : y v+t ≤ W) : InBox W (perturb y v t) := by
  intro u
  by_cases h : u=v
  · subst u
    simpa [perturb] using And.intro hl hu
  · simpa [perturb,h] using hy u

/-- The squared hinge has a global quadratic upper model, including when
the change in price makes an old deficit appear or disappear. -/
private theorem hinge_upper (a t : ℝ) :
    (max (a-t) 0)^2 ≤ (max a 0)^2-2*t*(max a 0)+t^2 := by
  have h : max (a-t) 0 ≤ |max a 0-t| :=
    max_le ((sub_le_sub_right (le_max_left a 0) t).trans (le_abs_self _)) (abs_nonneg _)
  have hs := pow_le_pow_left₀ (le_max_right (a-t) 0) h 2
  rw [sq_abs] at hs
  nlinarith only [hs]

private theorem moved_deficit (w : Edge n → ℝ) (y : Fin n → ℝ) (v : Fin n)
    (e : Edge n) (t : ℝ) :
    deficit w (perturb y v t) e =
      max ((w e-y e.lo-y e.hi) - if e.lo=v ∨ e.hi=v then t else 0) 0 := by
  unfold deficit perturb
  by_cases hl : e.lo=v
  · have hh : e.hi ≠ v := fun he => e.lt.ne (hl.trans he.symm)
    simp only [hl,hh,if_true,if_false,true_or,add_zero]
    congr 1
    ring
  · by_cases hh : e.hi=v
    · simp [hl,hh]; congr 1; ring
    · simp [hl,hh]

/-- Upper Taylor bound on the actual objective when only vertex v moves.
The quadratic coefficient uses all edges, which suffices for the sign of
the directional derivative. The linear term uses exactly the incident edges. -/
private theorem objective_step (B : Finset (Edge n)) (w : Edge n → ℝ) (y : Fin n → ℝ)
    (v : Fin n) (t m k : ℝ) (hk : 0 ≤ k) :
    objective B w m k (perturb y v t) ≤ objective B w m k y +
      t*coordinateGradient B w y m k v + (m/2+(B.card:ℝ)*k/2)*t^2 := by
  classical
  let vert (x : ℝ) := x+m/2*x^2
  let lin (e : Edge n) : ℝ := if e.lo=v ∨ e.hi=v then deficit w y e else 0
  have hvertex (u : Fin n) : vert (perturb y v t u) = vert (y u) +
      if u=v then (1+m*y v)*t+m/2*t^2 else 0 := by
    by_cases h : u=v
    · subst u; simp [perturb,vert]; ring
    · have hpert : perturb y v t u = y u := by unfold perturb; rw [if_neg h,add_zero]
      rw [hpert,if_neg h,add_zero]
  have hv : (∑ u, vert (perturb y v t u)) = (∑ u, vert (y u))+(1+m*y v)*t+m/2*t^2 := by
    simp only [hvertex,sum_add_distrib]
    simp [add_assoc]
  have hedge (e : Edge n) : k/2*(deficit w (perturb y v t) e)^2 ≤
      k/2*(deficit w y e)^2-(k*t)*lin e+k/2*t^2 := by
    rw [moved_deficit]
    by_cases h : e.lo=v ∨ e.hi=v
    · simp only [if_pos h,lin,deficit]
      have H := mul_le_mul_of_nonneg_left (hinge_upper (w e-y e.lo-y e.hi) t)
        (show 0 ≤ k/2 by positivity)
      linarith only [H]
    · simp only [if_neg h,lin,deficit,sub_zero,mul_zero]
      nlinarith only [mul_nonneg hk (sq_nonneg t)]
  have hedges := sum_le_sum (s := B) (fun e _ => hedge e)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hedges
  have hlin : (∑ e ∈ B, lin e) = ∑ e ∈ incidentEdges B v, deficit w y e := by
    simp [incidentEdges,sum_filter,lin]
  rw [hlin] at hedges
  change (∑ u, vert (perturb y v t u)) + _ ≤ ((∑ u, vert (y u))+_)+_+_
  rw [hv]
  unfold coordinateGradient
  simp only [← mul_sum]
  linarith only [hedges]

/-- A function bounded above near zero by g*t+C*t² cannot have a
right-sided minimum at zero if its linear coefficient g is negative. -/
private theorem nonneg_of_small_steps (g C room : ℝ) (hC : 0 ≤ C) (hroom : 0 < room)
    (h : ∀ t, 0 < t → t ≤ room → 0 ≤ t*g+C*t^2) : 0 ≤ g := by
  by_contra! hg
  have hden : 0 < C+1 := by linarith
  let t := min room (-g/(C+1))
  have ht : 0 < t := lt_min hroom (div_pos (neg_pos.mpr hg) hden)
  have upper : t*(C+1) ≤ -g := (le_div_iff₀ hden).1 (min_le_right _ _)
  have hneg : g+C*t < 0 := by nlinarith only [upper,ht]
  have H := h t ht (min_le_left _ _)
  nlinarith only [mul_neg_of_pos_of_neg ht hneg,H]

/-- At a constrained minimum the gradient is nonnegative when the price
may increase and nonpositive when it may decrease. Both implications
are intentionally strict in slack; if W=0 there is no feasible direction. -/
theorem coordinate_optimality (B : Finset (Edge n)) (w : Edge n → ℝ) (y : Fin n → ℝ)
    (m k W : ℝ) (hm : 0 ≤ m) (hk : 0 ≤ k) (hy : InBox W y)
    (hmin : ∀ z, InBox W z → objective B w m k y ≤ objective B w m k z) (v : Fin n) :
    (y v < W → 0 ≤ coordinateGradient B w y m k v) ∧
    (0 < y v → coordinateGradient B w y m k v ≤ 0) := by
  let g := coordinateGradient B w y m k v
  let C := m/2+(B.card:ℝ)*k/2
  have hC : 0 ≤ C := by unfold C; positivity
  have variation (t : ℝ) (hl : 0 ≤ y v+t) (hu : y v+t ≤ W) : 0 ≤ t*g+C*t^2 := by
    have h₁ := hmin _ (perturb_box W y v t hy hl hu)
    have h₂ := objective_step B w y v t m k hk
    change objective B w m k (perturb y v t) ≤ objective B w m k y + t*g + C*t^2 at h₂
    linarith only [h₁,h₂]
  constructor
  · intro hlt
    apply nonneg_of_small_steps g C (W-y v) hC (sub_pos.mpr hlt)
    intro t ht hu
    exact variation t (by linarith [(hy v).1]) (by linarith)
  · intro hlt
    have H := nonneg_of_small_steps (-g) C (y v) hC hlt (by
      intro t ht hu
      have h := variation (-t) (by linarith) (by linarith [(hy v).2])
      nlinarith only [h])
    change g ≤ 0
    linarith


private theorem projection_fixed {y W g s : ℝ} (hlo : 0 ≤ y) (hhi : y ≤ W) (hs : 0 ≤ s)
    (hp : y < W → 0 ≤ g) (hm : 0 < y → g ≤ 0) :
    min W (max (y-s*g) 0)=y := by
  by_cases hW : W=0
  · have hy : y=0 := by linarith
    rw [hW,hy,min_eq_left (le_max_right _ _)]
  have hWp : 0 < W := lt_of_le_of_ne (hlo.trans hhi) (Ne.symm hW)
  by_cases h0 : y=0
  · subst y
    have hsg := mul_nonneg hs (hp hWp)
    rw [max_eq_right (by linarith : 0-s*g ≤ 0),min_eq_right hWp.le]
  have hyp : 0 < y := lt_of_le_of_ne hlo (Ne.symm h0)
  by_cases htop : y=W
  · subst W
    have hsg := mul_nonpos_of_nonneg_of_nonpos hs (hm hyp)
    exact min_eq_left ((by linarith : y ≤ y-s*g).trans (le_max_left _ _))
  have hg := le_antisymm (hm hyp) (hp (lt_of_le_of_ne hhi htop))
  simp [hg,max_eq_left hlo,min_eq_right hhi]

/-- One simultaneous graph-price update, instantiating the scalar
projected update with the actual incident edges and their other endpoints. -/
noncomputable def graphUpdate (B : Finset (Edge n)) (w : Edge n → ℝ)
    (W s m k : ℝ) (y : Fin n → ℝ) (v : Fin n) : ℝ :=
  projectedUpdate W s m k (incidentEdges B v) w (y v) (fun e => y (otherEndpoint v e))

private theorem endpoint_deficit (B : Finset (Edge n)) (w : Edge n → ℝ) (y : Fin n → ℝ)
    (v : Fin n) (e : Edge n) (he : e ∈ incidentEdges B v) :
    max (w e-y v-y (otherEndpoint v e)) 0=deficit w y e := by
  obtain ⟨_,hl|hh⟩ := Finset.mem_filter.mp he
  · subst v; simp [otherEndpoint,deficit]
  · subst v; simp [otherEndpoint,deficit,e.lt.ne]; congr 1; ring

theorem update_fixed_of_minimum (B : Finset (Edge n)) (w : Edge n → ℝ) (y : Fin n → ℝ)
    (m k W s : ℝ) (hm : 0 ≤ m) (hk : 0 ≤ k) (hs : 0 ≤ s) (hy : InBox W y)
    (hmin : ∀ z, InBox W z → objective B w m k y ≤ objective B w m k z) :
    graphUpdate B w W s m k y = y := by
  funext v
  obtain ⟨hr,hl⟩ := coordinate_optimality B w y m k W hm hk hy hmin v
  have hsum := Finset.sum_congr rfl (endpoint_deficit B w y v)
  change min W (max (y v-s*(1+m*y v-k*∑ e ∈ incidentEdges B v,
    max (w e-y v-y (otherEndpoint v e)) 0)) 0)=y v
  rw [hsum]
  exact projection_fixed (hy v).1 (hy v).2 hs hr hl

/-- This fixed point uses the actual minimizer of Price.potential. -/
theorem bestPrices_fixed (B : Finset (Edge n)) (w : Edge n → ℝ)
    (m k W s : ℝ) (hm : 0 ≤ m) (hk : 0 ≤ k) (hs : 0 ≤ s) (hW : 0 ≤ W) :
    graphUpdate B w W s m k (bestPrices B w m k W hW)=bestPrices B w m k W hW := by
  have H := (exists_price_minimum B w m k W hW).choose_spec
  exact update_fixed_of_minimum B w _ m k W s hm hk hs H.1 H.2

/-- Every old edge has small deficit at the true minimizer. If an
endpoint is at W, the cap on the original edge weight gives zero deficit. -/
theorem old_edge_deficit_le (B : Finset (Edge n)) (w : Edge n → ℝ)
    (m k W : ℝ) (hm : 0 ≤ m) (hk : 0 < k) (hW : 0 ≤ W)
    (e : Edge n) (he : e ∈ B) (hw : w e ≤ W) :
    deficit w (bestPrices B w m k W hW) e ≤ (1+m*W)/k := by
  let y := bestPrices B w m k W hW
  have hmin := (exists_price_minimum B w m k W hW).choose_spec
  have hbox : InBox W y := hmin.1
  change deficit w y e ≤ _
  by_cases htop : y e.lo = W
  · have hz : deficit w y e = 0 := by
      unfold deficit
      exact max_eq_right (by linarith [(hbox e.hi).1])
    rw [hz]
    positivity
  · have hlt : y e.lo < W := lt_of_le_of_ne (hbox e.lo).2 htop
    have hg := (coordinate_optimality B w y m k W hm hk.le hbox hmin.2 e.lo).1 hlt
    have hmem : e ∈ incidentEdges B e.lo := mem_filter.mpr ⟨he,Or.inl rfl⟩
    have hsum := Finset.single_le_sum (f := deficit w y)
      (fun f _ => le_max_right (w f-y f.lo-y f.hi) 0) hmem
    have hmul := mul_le_mul_of_nonneg_left hsum hk.le
    have hcap := mul_le_mul_of_nonneg_left (hbox e.lo).2 hm
    unfold coordinateGradient at hg
    apply (le_div_iff₀ hk).2
    linarith only [hg,hmul,hcap]

end MatchingPTAS.Price
