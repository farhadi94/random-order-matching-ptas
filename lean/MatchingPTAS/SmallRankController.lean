import MatchingPTAS.WeightKnownLabels
import MatchingPTAS.WeightAllWeights
import MatchingPTAS.SmallMatching

/-! A known horizon reveals whether the entire input fits in the fallback
buffer. If that buffer is too short, the input itself certifies the rank
threshold required by the random sampling argument. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources UnknownLength Finset PrefixOrders

private def emptyBranch (n : ℕ) : Labeled n :=
  labeledArchive (n:=n) (k:=0) (cap:=0) (fun _ _ _ => false) (fun _ => 1) 0 0

def bufferedBranch (n cap L W : ℕ) : Labeled n :=
  polyBank (fun _ : Fin 1 => emptyBranch n) (fun _ => 0) (fun _ => 0) cap L W

private theorem buffered_kernel (q : List (Record n)) (cap L W : ℕ) (fits : q.length≤cap) :
    kernel (bufferedBranch n cap L W).core q=PMF.pure (bufferAnswer L W q) := by
  unfold bufferedBranch
  rw [poly_kernel,if_pos fits]

def byHorizon (n threshold L W : ℕ) (big : ℕ → Labeled n) (N : ℕ) : Labeled n :=
  if N≤2*n*threshold then bufferedBranch n (2*n*threshold) L W else big (min N (n*n))

theorem fixed_from_large_here (η : ℝ) (positive : 0<η) (W : ℕ) (hW : 0<W) :
    ∃L : ℕ, ∀ {n} (threshold : ℕ) (big : ℕ → Labeled n) (δ : ℝ), 0≤δ →
    ∀G : GraphInput n, IntegerInput G W →
    (∀P, Feasible G.edges P → (∀Q,Feasible G.edges Q → Q.card≤P.card) → threshold<P.card → 2*n*threshold<G.edges.card →
      1-δ≤((big G.edges.card).core.successProbability G η).toReal) →
      1-δ≤((byHorizon n threshold L W big G.edges.card).core.successProbability G η).toReal := by
  obtain ⟨L,decode⟩ := buffer_correct η positive W hW
  refine ⟨L,?_⟩
  intro n threshold big δ hd G weights large
  let cap := 2*n*threshold
  by_cases short : G.edges.card≤cap
  · rw [byHorizon,if_pos short]
    have prob : (bufferedBranch n cap L W).core.successProbability G η=1 := by
      apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
      intro M obs
      obtain ⟨q,hq,hM⟩ := (PMF.mem_support_bind_iff _ _ _).mp obs
      have ord := (G.mem_orders q).mpr ((G.uniformOrder_support q).mp hq)
      have len := (order_length (S:=G.records) ord).trans (records_card G)
      change M ∈ (kernel (bufferedBranch n cap L W).core q).support at hM
      rw [buffered_kernel q cap L W (len ▸ short)] at hM
      exact (PMF.mem_support_pure_iff _ _).mp hM ▸ decode G q ord weights
    rw [prob,ENNReal.toReal_one];linarith
  · rw [byHorizon,if_neg short,min_eq_left (edge_count_cap G)]
    obtain ⟨P,feas,best⟩ := exists_optimal G.edges Finset.card
    apply large P feas best _ (lt_of_not_ge short)
    by_contra! low
    exact short ((small_matching_buffer feas best).trans (Nat.mul_le_mul_left _ low))

theorem fixed_from_large (η : ℝ) (positive : 0<η) (W : ℕ) (hW : 0<W) :
    ∃L : ℕ, ∀ {n} (threshold : ℕ) (big : ℕ → Labeled n) (δ : ℝ), 0≤δ →
    (∀G : GraphInput n, IntegerInput G W →
      ∀P, Feasible G.edges P → (∀Q,Feasible G.edges Q → Q.card≤P.card) → threshold<P.card →
      1-δ≤((big G.edges.card).core.successProbability G η).toReal) →
    ∀G : GraphInput n, IntegerInput G W →
      1-δ≤((byHorizon n threshold L W big G.edges.card).core.successProbability G η).toReal := by
  obtain ⟨L,one⟩:=fixed_from_large_here η positive W hW
  refine ⟨L,?_⟩
  intro n threshold big δ hd large G weights
  exact one threshold big δ hd G weights (fun P hp best high _=>large G weights P hp best high)

end MatchingPTAS.WeightBlocks
