import MatchingPTAS.EligibilityStability
import MatchingPTAS.PriceRoundParameters
import MatchingPTAS.CensorMoments

/-! Building the inner-round graph data with its actual changed vertex set,
and charging that change against the early censored graph's ball moment. -/
namespace MatchingPTAS.EligibilityStability
open scoped NNReal
open Finset PriceRound LocalPatterns Concentration
variable {n : ℕ}

theorem tolerance_before_sampling (t C : ℝ) (ht : 0 < t) (hC : 0 ≤ C) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ+Real.sqrt (ξ*C) ≤ t := by
  let ξ := min (t/2) ((t/2)^2/(C+1))
  have hden : 0 < C+1 := by linarith
  have hξ : 0 < ξ := lt_min (by positivity) (by positivity)
  have h₁ : ξ ≤ t/2 := min_le_left _ _
  have h₂ : ξ ≤ (t/2)^2/(C+1) := min_le_right _ _
  have hc := (le_div_iff₀ hden).mp h₂
  have hroot : Real.sqrt (ξ*C) ≤ t/2 := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    linarith only [hc,hξ]
  exact ⟨ξ,hξ,by linarith⟩

noncomputable def realize (G H K J Kplus : Finset (Edge n)) (X Z : Finset (Fin n))
    (R d : ℕ) (rule : Fin n → Finset (Edge n) → Bool) (side : Fin n → Bool) (w : Edge n → ℕ)
    (W : ℕ) (hW : 0 < W) (weights : ∀ e ∈ G, 1 ≤ w e ∧ w e ≤ W)
    (grow : K ⊆ Kplus) (stored : Kplus ⊆ G) (suffix : J ⊆ G) (fresh : Disjoint K J) : RoundData n :=
  let B := clear X H
  let F := eligible rule B R d
  let F' := eligible rule (clear Z B) R d
  { G:=G, K:=K, K₀:=clear Z K, J:=J, Kplus:=Kplus, F:=F, F':=F', Y:=damage Z F F',
    side:=side, w:=w,W:=W,positive:=hW,weights:=weights,view_sub:=filter_subset _ _,
    old_sub:=grow,plus_sub:=stored,suffix_sub:=suffix,fresh:=fresh,
    view_agrees:=fun _ he hl hr => mem_filter.mpr ⟨he,(outside_damage hl).1,(outside_damage hr).1⟩,
    eligible_agrees:=fun _ h => (outside_damage h).2 }

/-- The recomputed predicate in this round is evaluated directly on the
old graph's edges present in the new stored view. Loss is uniform for the
fresh set Z, with the old sampling moment fixed before that choice. -/
theorem realized_tolerance (G H K J Kplus : Finset (Edge n)) (X Z : Finset (Fin n))
    (R d : ℕ) (rule : Fin n → Finset (Edge n) → Bool) (side : Fin n → Bool) (w : Edge n → ℕ)
    (W : ℕ) (hW : 0 < W) (weights : ∀ e ∈ G, 1 ≤ w e ∧ w e ≤ W)
    (hH : H ⊆ K) (grow : K ⊆ Kplus) (stored : Kplus ⊆ G) (suffix : J ⊆ G) (fresh : Disjoint K J)
    (ξ C r t : ℝ) (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hr : 0 ≤ r) (hscale : r ≤ opt G w)
    (choice : ξ+Real.sqrt (ξ*C) ≤ t) (small : (Z.card:ℝ) ≤ ξ*r)
    (mom : ((∑ v, ((ball (clear X H) v (R+2)).card-1)^2 : ℕ):ℝ) ≤ C*r) :
    let a := realize G H K J Kplus X Z R d rule side w W hW weights grow stored suffix fresh
    a.F' = eligible rule (clear X (H ∩ a.K₀)) R d ∧
    (∀ e, e.lo ∉ a.Y → e.hi ∉ a.Y → (e ∈ a.old ↔ e ∈ a.view)) ∧
    (a.Y.card:ℝ) ≤ t*a.omega := by
  let a := realize G H K J Kplus X Z R d rule side w W hW weights grow stored suffix fresh
  refine ⟨?_,fun e hl hh => ⟨fun h => a.old_view h hl hh,fun h => a.view_old h hl hh⟩,?_⟩
  · change eligible rule (clear Z (clear X H)) R d = eligible rule (clear X (H ∩ clear Z K)) R d
    rw [reapply_old_censor H K X Z hH]
  · have bound := damage_bound rule (clear X H) Z R d ξ C r hξ hC hr small mom
    have hpos : 0 ≤ ξ+Real.sqrt (ξ*C) := add_nonneg hξ (Real.sqrt_nonneg _)
    exact bound.trans (mul_le_mul choice hscale hr (hpos.trans choice))

/-- A single earlier high-probability moment event controls every later
deletion that obeys the size bound; the sets may depend arbitrarily on
the earlier coins. -/
theorem adaptive_damage_tail {m : ℕ} (e : Fin m → Edge n) (p : ℝ≥0) (hp : 0 < p) (hp' : p ≤ 1)
    (R d K : ℕ) (t ξ C r : ℝ) (hm : 0 < m) (ht : 0 ≤ t) (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (rule : Fin n → Finset (Edge n) → Bool) (Z : (Fin m → Bool) → Finset (Fin n))
    (calibrate : 2*m*((2/(p:ℝ))^((R+2)+2*(R+2))*((R+2)+2*(R+2)).factorial*Real.exp p)+t ≤ C*r) :
    let H := EndpointSample.remaining e
    let bad := fun z => damage (Z z) (eligible rule (H z) R d) (eligible rule (clear (Z z) (H z)) R d)
    let s := (R+2)+2*(R+2)
    let W := (1+2*(K:ℝ))^s
    productMean (fun _ : Fin m => EndpointSample.sampleCoin p hp') (fun z => if
      ((Z z).card:ℝ) ≤ ξ*r ∧ (ξ+Real.sqrt (ξ*C))*r < ((bad z).card:ℝ) then (1:ℝ) else 0)
      ≤ Real.exp (-2*t^2/(m*(2*W)^2)) + n*(1-(p:ℝ))^(K+1) := by
  have tail := EndpointSample.squared_ball_tail e p hp hp' (R+2) K t hm ht
  apply le_trans _ tail
  apply product_mono
  intro z
  split_ifs with large moment moment
  · norm_num
  · exfalso
    have H := damage_bound rule (EndpointSample.remaining e z) (Z z) R d ξ C r hξ hC hr large.1
      ((not_le.mp moment).le.trans calibrate)
    exact (not_lt_of_ge H) large.2
  all_goals norm_num

end MatchingPTAS.EligibilityStability
