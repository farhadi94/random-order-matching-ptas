import MatchingPTAS.ImprovementSeedGuarantee
import MatchingPTAS.ImprovementSeedRadiusData

/-! # Randomized fixed-radius matching approximation on bounded-degree graphs -/
noncomputable section
namespace MatchingPTAS.Improvement
open LocalPatterns

/-- The second assertion of the short local seed lemma, on the paper's finite
edge model. The output uses T independent fair bits per vertex; at a root it
depends only on the graph, the weights, and these bits inside a fixed radius R.
For every tape the output is feasible, and for large rank the failure
probability is exponentially small. -/
theorem randomized_local_seed (a : ℝ) (ha : 0<a) (W d : ℕ) (hW : 0<W) :
    ∃ (L T R r₀ : ℕ) (c : ℝ), 0<c ∧
    ∀ (n : ℕ) (B : Finset (Edge n)) (w : Edge n → ℕ) (r Ω : ℕ),
      (∀ v, (closedNeighborhood B v).card ≤ d+1) →
      (∀ e ∈ B, 1 ≤ w e ∧ w e ≤ W) → r₀ ≤ r → r ≤ Ω → boundedOpt B w ≤ Ω →
      (∀ zs, Feasible B (seedOutput B w L ∅ zs)) ∧
      (∀ (v : Fin n) (e : Edge n), e.Incident v → ∀ (zs : List (Fin n → Bool)), zs.length = T →
        (e ∈ seedOutput B w L ∅ zs ↔ e ∈ seedOutput (view B v (T*(L+1)+1)) w L ∅ zs) ∧
        ∀ (w' : Edge n → ℕ) (zs' : List (Fin n → Bool)),
          labelsAgree B v R w w' → List.Forall₂ (colorsAgree B v R) zs zs' →
          (e ∈ seedOutput B w L ∅ zs ↔ e ∈ seedOutput B w' L ∅ zs')) ∧
      tapeMean T (fun zs => if (value w (seedOutput B w L ∅ zs) : ℝ)+a*Ω < boundedOpt B w then 1 else 0)
        ≤ Real.exp (-c*r) := by
  obtain ⟨L,T,r₀,c,hc,rule⟩ := local_seed_rank a ha W d hW
  refine ⟨L,T,T*(L+2)+1,r₀,c,hc,?_⟩
  intro n B w r Ω degree weights size bound opt
  obtain ⟨fe,prob⟩ := rule n B w r Ω degree weights size bound opt
  refine ⟨fe,?_,prob⟩
  intro v e hev zs length
  refine ⟨by simpa [length] using seedOutput_view B w zs L v e hev,?_⟩
  intro w' zs' labels colors
  have le : 0+zs.length*(L+2) ≤ T*(L+2)+1 := by rw [length]; omega
  exact seedOutput_data B w w' zs zs' L v 0 ∅ ∅ ⟨Finset.empty_subset _,isMatching_empty⟩
    ⟨Finset.empty_subset _,isMatching_empty⟩ (fun _ _ _ _ => Iff.rfl)
    (fun u hu => labels u (ball_grows _ _ le hu))
    (colors.imp (fun _ _ h u hu => h u (ball_grows _ _ le hu)))
    v (Finset.mem_singleton_self _) e hev

end MatchingPTAS.Improvement
