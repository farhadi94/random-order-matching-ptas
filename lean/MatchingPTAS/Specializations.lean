import MatchingPTAS.Stream

/-! On unit-weight inputs the weighted success event is exactly the
cardinality approximation event. A supplied bipartition is respected by
every edge of any feasible returned matching. -/
noncomputable section
namespace MatchingPTAS
open Finset

theorem GraphInput.unit_good (G : GraphInput n) (unit : ∀ e∈G.edges,G.w e=1)
    {ε : ℝ} (he : ε≤1) (M : Finset (Edge n)) :
    G.good ε M ↔ Feasible G.edges M ∧ ∀ P,Feasible G.edges P → (1-ε)*(P.card:ℝ)≤(M.card:ℝ) := by
  have wt (P) (h : Feasible G.edges P) : weight G.w P=(P.card:ℚ) := by
    rw [← unitWeight P]
    apply sum_congr rfl
    intro e he
    exact unit e (h.1 he)
  let Q := optimumMatching G.edges G.w
  obtain ⟨hq,best⟩ := optimumMatching_spec G.edges G.w
  have opt : (optimumWeight G.edges G.w:ℝ)=(Q.card:ℝ) := by exact_mod_cast wt Q hq
  constructor
  · rintro ⟨hm,acc⟩
    have out : (weight G.w M:ℝ)=(M.card:ℝ) := by exact_mod_cast wt M hm
    rw [opt,out] at acc
    refine ⟨hm,fun P hp => ?_⟩
    have pbig := best P hp
    rw [wt P hp,wt Q hq] at pbig
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast pbig) (sub_nonneg.mpr he)).trans acc
  · rintro ⟨hm,acc⟩
    refine ⟨hm,?_⟩
    rw [opt,wt M hm]
    exact_mod_cast acc Q hq

theorem OnePass.unit_probability (A : OnePass n) (G : GraphInput n) (unit : ∀ e∈G.edges,G.w e=1)
    {ε : ℝ} (he : ε≤1) :
    A.successProbability G ε = (A.output G).toOuterMeasure
      {M | Feasible G.edges M ∧ ∀ P,Feasible G.edges P → (1-ε)*(P.card:ℝ)≤(M.card:ℝ)} := by
  unfold OnePass.successProbability
  congr 1
  exact Set.ext (fun M => G.unit_good unit he M)

theorem OnePass.bipartite_probability (A : OnePass n) (G : GraphInput n) (side : Fin n → Bool)
    (crosses : ∀ e∈G.edges,side e.lo≠side e.hi) (ε : ℝ) :
    A.successProbability G ε = (A.output G).toOuterMeasure
      {M | G.good ε M ∧ ∀ e∈M,side e.lo≠side e.hi} := by
  unfold OnePass.successProbability
  congr 1
  apply Set.ext
  intro M
  exact ⟨fun h => ⟨h,fun e he => crosses e (h.1.1 he)⟩,And.left⟩

end MatchingPTAS
