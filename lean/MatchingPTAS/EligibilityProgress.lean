import MatchingPTAS.EligibilityRound
import MatchingPTAS.EligibilityFreshCut

/-! A fresh physical endpoint sample and degree cutoff give the hypotheses
for the weighted potential increment without assuming any change bound on
the eligibility predicate or any agreement of the old and new subgraphs. -/
namespace MatchingPTAS.EligibilityStability
open Finset PriceRound Price LocalPatterns
variable {n : ℕ}

theorem fresh_view_degree (a : RoundData n) (d : ℕ) (H : Finset (Edge n))
    (hc : a.K₀ = trim H d) (v : Fin n) : (incidentEdges a.view v).card ≤ d := by
  classical
  by_cases hv : (incident H v).card ≤ d
  · apply (card_le_card (show incidentEdges a.view v ⊆ incident H v from ?_)).trans hv
    intro e he
    obtain ⟨he',inc⟩ := mem_filter.mp he
    have hK := (mem_filter.mp he').1
    rw [hc] at hK
    exact mem_filter.mpr ⟨(mem_filter.mp hK).1,inc.imp Eq.symm Eq.symm⟩
  · suffices h : incidentEdges a.view v=∅ by simp [h]
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he',inc⟩ := mem_filter.mp he
    have hK := (mem_filter.mp he').1
    rw [hc] at hK
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hK
    exact inc.elim (fun h => hv (h ▸ hl)) (fun h => hv (h ▸ hr))

/-- Pick the deletion tolerance prior to the fresh censor's degree bound,
then pick a price-iteration radius from that degree. -/
theorem fresh_round_progress (W : ℕ) (hW : 0 < W) (τ β C : ℝ) (hτ : 0 < τ)
    (hτ' : τ ≤ 1/32) (hb : 0 < β) (hC : 0 ≤ C) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ degree : ℕ, ∃ T : ℕ, ∀ {n : ℕ}
      (G H K J Kplus D : Finset (Edge n)) (X : Finset (Fin n))
      (R d : ℕ) (rule : Fin n → Finset (Edge n) → Bool) (side : Fin n → Bool)
      (w : Edge n → ℕ) (weights : ∀ e ∈ G, 1 ≤ w e ∧ w e ≤ W)
      (hH : H ⊆ K) (grow : K ⊆ Kplus) (stored : Kplus ⊆ G) (suffix : J ⊆ G) (fresh : Disjoint K J)
      (r : ℝ) (hr : 0 ≤ r) (hscale : r ≤ opt G w),
      let Z := removed K D degree
      let a := realize G H K J Kplus X Z R d rule side w W hW weights grow stored suffix fresh
      let m := 4*τ/W
      let k := 1/τ
      let s := 1/(m+k*degree)
      (Z.card:ℝ) ≤ ξ*r →
      ((∑ v, ((ball (clear X H) v (R+2)).card-1)^2 : ℕ):ℝ) ≤ C*r →
      ∀ Q, Feasible (select a.G a.F a.side) Q →
      mass w Q ≤ mass w (Q ∩ (K ∪ J))+τ*a.omega →
      a.Capture τ β (priceIterates a.view a.wr W s m k T) →
      opt a.old w + 32*τ*a.omega ≤ mass w Q →
      potential a.old a.wr m k W (by positivity) + (roundGain W τ β/2)*a.omega ≤
        potential a.newGraph a.wr m k W (by positivity) := by
  obtain ⟨ξ,hξ,hchoice⟩ := tolerance_before_sampling (tolerance W τ β) C
    (round_constants_pos W hW τ β hτ hb).2 hC
  refine ⟨ξ,hξ,?_⟩
  intro degree
  obtain ⟨T,hT⟩ := local_progress W hW τ β hτ hτ' hb degree
  refine ⟨T,?_⟩
  intro n G H K J Kplus D X R d rule side w weights hH grow stored suffix fresh r hr hscale
  dsimp only
  intro small mom Q feas missed capture gap
  let Z := removed K D degree
  let a := realize G H K J Kplus X Z R d rule side w W hW weights grow stored suffix fresh
  have hy := (realized_tolerance G H K J Kplus X Z R d rule side w W hW weights hH grow stored suffix fresh
    ξ C r (tolerance W τ β) hξ.le hC hr hscale hchoice small mom).2.2
  have hc : a.K₀ = trim (clear (coveredVertices D) K) degree := (fresh_trim_eq K D degree).symm
  exact hT a rfl (fresh_view_degree a degree _ hc) Q feas missed hy capture gap

end MatchingPTAS.EligibilityStability
