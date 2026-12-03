import MatchingPTAS.PatternScoreCoefficient
import MatchingPTAS.SamplingGraphEstimator

/-! Coefficients supplied to the two-interval estimator. Their signed sum
is exactly the sum of the actual squared scores at the candidate neighbors. -/
namespace MatchingPTAS.Concentration
open Finset LocalPatterns
variable {n : ℕ}

theorem tagged_sum (H A : Finset (Edge n)) (v : Fin n) (R K : ℕ)
    (g : Edge n × Finset (Edge n) → ℚ) :
    ∑ q ∈ tagged H A v R K, g q =
      ∑ e ∈ A, ∑ Q ∈ smallSupports (view H (opposite e v) R) K, g (e,Q) := by
  classical
  unfold tagged
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_image]
    intro a _ b _ h
    exact congrArg Prod.snd h
  · intro e _ f _ hne
    apply Finset.disjoint_left.mpr
    intro q he hf
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp hf
    exact hne (congrArg Prod.fst h).symm

theorem neighbor_coefficients (P : Polynomial ℚ) (r K : ℕ) :
    ∃ (D : ℕ) (C : ℚ), 0<C ∧ ∀ {n : ℕ} (H J : Finset (Edge n)) (v : Fin n)
      (rule : Fin n → Finset (Edge n) → ℚ) (_ : ∀ w Q, |rule w Q| ≤ 1),
      let f := fun w T => rule w (view T w r)
      let c := fun (q : NeighborTerm H J v (r+2) D) =>
        coeff (fun T => rawScore P (f (opposite q.val.1 v)) K T ^ 2) q.val.2
      (∀ q, |c q| ≤ C) ∧
      ∑ q, c q = ∑ e ∈ incident J v, rawScore P (f (opposite e v)) K H ^ 2 := by
  classical
  obtain ⟨D,C,bound⟩ := squared_coefficients P K
  refine ⟨D,|C|+1,by positivity,fun {n} H J v rule hr => ?_⟩
  intro f c
  have h w Q := bound Q (f w) (fun T => hr w (view T w r))
  constructor
  · intro q
    apply (h _ _).2.trans
    linarith [le_abs_self C]
  · let g := fun q : Edge n × Finset (Edge n) => coeff (fun T => rawScore P (f (opposite q.1 v)) K T ^ 2) q.2
    change ∑ q : NeighborTerm H J v (r+2) D, g q.val = _
    rw [Finset.sum_coe_sort,tagged_sum]
    apply Finset.sum_congr rfl
    intro e _
    let w := opposite e v
    let U := view H w (r+2)
    let val := fun T => rawScore P (f w) K T ^ 2
    calc
      _ = ∑ Q ∈ U.powerset, coeff val Q := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro Q hQ hsmall
        have hh : D<Q.card := lt_of_not_ge (fun hk => hsmall (Finset.mem_filter.mpr ⟨hQ,hk⟩))
        exact (h w Q).1 hh
      _ = val U := reconstruct _ _
      _ = _ := congrArg (fun x : ℚ => x^2) (rawScore_locality H w r K P (rule w))

end MatchingPTAS.Concentration
