import MatchingPTAS.AllWeightsFromLarge
import MatchingPTAS.PublicConfidence

/-! On an input with at most twice the number of vertices times the rank
cutoff in edges, the full arbitrary-weight, unknown-length algorithm has
its approximation guarantee. This also covers every input whose maximum
matching has cardinality at most the cutoff. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Finset UnknownLength

theorem sparse_success (ε : ℝ) (he : 0<ε) :
    let b:=max 20 ⌈11/ε⌉₊
    ∃sRadius eRadius : ℕ,∀n T (δ : ℝ),0<δ→δ≤1→∀big : ℕ→Labeled n,∀G : GraphInput n,
      G.edges.card≤2*n*T ∨ (∀P,Feasible G.edges P → P.card≤T) →
      let A:=wrapped (le_max_left 20 ⌈11/ε⌉₊) n T sRadius eRadius (confidenceBits δ) big
      (∀M∈(A.output G).support,Feasible G.edges M) ∧ 1-δ≤(A.successProbability G ε).toReal := by
  intro b
  obtain ⟨s,e,localBound⟩:=all_inputs_on_subgraphs ε he
  refine ⟨s,e,?_⟩
  intro n T δ hd small big G short
  apply localBound n T (confidenceBits δ) δ hd (confidence_bits δ hd small).1 big G
  intro B sub weights P feas best high long
  rcases short with edges|rank
  · exact False.elim ((not_lt_of_ge ((card_le_card sub).trans edges)) long)
  · exact False.elim ((not_lt_of_ge (rank P ⟨feas.1.trans sub,feas.2⟩)) high)

end MatchingPTAS.WeightBlocks
