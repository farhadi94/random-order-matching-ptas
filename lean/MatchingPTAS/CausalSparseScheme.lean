import MatchingPTAS.WeightSparseSuccess
import MatchingPTAS.CausalPublicSpace

/-! The configured algorithm already has its accuracy and between-record
storage guarantees unconditionally on sparse inputs and on low-matching-
number inputs. The same algorithm and public parameters are used for the
remaining case. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources WeightBlocks

theorem sparse_scheme (ε : ℝ) (he : 0<ε) :
    let b:=max 20 ⌈11/ε⌉₊
    ∀{τ : ℚ}(t : TuningInput (b^b) τ) (I Q K : ℕ),
    ∃sRadius eRadius : ℕ,∃C : ℝ,∃E : ℕ,0<C ∧
      ∀(n B : ℕ),0<n→∀δ : ℝ,0<δ→δ≤1→
      let h:=confidenceBits δ
      let T:=publicThreshold t I n h b K
      let A:=wrapped (le_max_left 20 ⌈11/ε⌉₊) n T sRadius eRadius h (fun N=>t.labeled I n h Q N inputUnits)
      (∃bits : ℕ,(bits:ℝ)≤C*n*streamLog n δ^E*(B+streamLog n δ) ∧ Nonempty (InputStates A B (n*n) ↪ Fin (2^bits))) ∧
      ∀G : GraphInput n,G.edges.card≤2*n*T ∨ (∀P,Feasible G.edges P→P.card≤T) →
        (∀M∈(A.output G).support,Feasible G.edges M) ∧ 1-δ≤(A.successProbability G ε).toReal := by
  intro b τ t I Q K
  have hb : 20≤b:=le_max_left _ _
  obtain ⟨sRadius,eRadius,accuracy⟩:=sparse_success ε he
  obtain ⟨C,E,pos,space⟩:=all_weight_public_space hb t I Q K
  refine ⟨sRadius,eRadius,C,E,pos,?_⟩
  intro n B hn δ hd small h T A
  refine ⟨space n B sRadius eRadius hn δ hd small,?_⟩
  exact accuracy n T δ hd small _

end MatchingPTAS.CausalCall
