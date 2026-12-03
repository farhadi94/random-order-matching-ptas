import MatchingPTAS.WeightOriginalPrefixSpace
import MatchingPTAS.WeightPublicBitBound

/-! A single algorithm with the paper's dyadic base and original-weight
decoder has both the approximation guarantee and bounded prefix states. -/
namespace MatchingPTAS.CausalCall
open Resources UnknownLength WeightBlocks

theorem original_accuracy_space (ε : ℝ) (pos : 0<ε) (small : ε<1) :
    let b:=paperBase ε
    let hb:20≤b:=(paper_base ε pos small).1
    ∃(τ : ℚ)(t : TuningInput (b^b) τ)(s e : ℕ),∀need : ℕ,
      ∃(Q R H K E : ℕ)(C : ℝ),need≤Q ∧ 0<C ∧ ∀n : ℕ,0<n→∀δ : ℝ,0<δ→δ≤1→
      let h:=confidenceBits δ
      let T:=publicThreshold t t.rounds n (h+1) b (t.errorCount t.rounds)
      let tries:=triesAt t b R H n h
      let r:=fairResidentPlan t hb t.rounds n h Q T s e tries
      let A:=originalRouter (by omega : 1<b) r
      tries≤K*logBudget n (h+1) ∧
      (∀B : ℕ,∃bits : ℕ,(bits:ℝ)≤C*n*streamLog n δ^E*(B+streamLog n δ) ∧
        Nonempty (InputStates A B (n*n) ↪ Fin (2^bits))) ∧
      ∀G : GraphInput n,(∀M∈(A.output G).support,Feasible G.edges M) ∧
        1-δ≤(A.successProbability G ε).toReal := by
  intro b hb
  obtain ⟨τ,t,s,e,steps⟩:=original_weight_accuracy ε pos small
  refine ⟨τ,t,s,e,?_⟩
  intro need
  obtain ⟨Q,R,H,K,guard,works⟩:=steps need
  obtain ⟨Z,E,storage⟩:=original_prefix_space hb t t.rounds Q
  obtain ⟨C,positive,limit⟩:=public_bits Z E
  refine ⟨Q,R,H,K,E,C,guard,positive,?_⟩
  intro n hn δ hd one h T tries r A
  obtain ⟨budget,success⟩:=works n hn δ hd one
  exact ⟨budget,fun B=>⟨_,limit n B hn δ hd one,storage n B h s e tries hn⟩,success⟩

end MatchingPTAS.CausalCall
