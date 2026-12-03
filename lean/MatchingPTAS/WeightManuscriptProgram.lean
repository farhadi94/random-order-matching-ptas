import MatchingPTAS.WeightCompiledStream
import MatchingPTAS.WeightOriginalAccuracySpace
import MatchingPTAS.WeightOriginalResourceParameters

/-! Choose the approximation parameters once. For each vertex count and
confidence precision, one implementation provides both the matching law
and the metered reader of its bounded-weight children. The input precision,
graph, stream length, and weight range are all quantified after this choice. -/
namespace MatchingPTAS.CausalCall
open Resources Resources.Serial UnknownLength WeightBlocks

def manuscriptProgramStatement (ε : ℝ) (pos : 0<ε) (small : ε<1) : Prop :=
    let b:=paperBase ε
    let hb:20≤b:=(paper_base ε pos small).1
    ∃(τ : ℚ)(t : TuningInput (b^b) τ)(s e Q R H Z d L : ℕ)(store fee : Polynomial ℕ),
      ∀n : ℕ,0<n→∀δ : ℝ,0<δ→δ≤1→
      let h:=confidenceBits δ
      let Λ:=logBudget n h
      let T:=publicThreshold t t.rounds n (h+1) b (t.errorCount t.rounds)
      let tries:=triesAt t b R H n h
      let A:=routedFairChild t hb t.rounds n h Q T s e tries
      let r:=fairResidentPlan t hb t.rounds n h Q T s e tries
      let p:=fairSourcePlan t hb t.rounds n h Q T s e tries
      let M:=originalRouter (lt_of_lt_of_le (by decide : 1<20) hb) r
      let S:=n*store.eval Λ
      ∃c : ChildReader A,RoutedChild (b:=b) A c.resident c.start c.step S (fee.eval (n+Λ+1)) S ∧
        routedLimit b n*r.limit≤Z*n*Λ^d ∧ p.rowsLimit≤Z*n*Λ^d ∧ p.radiusLimit≤L ∧
        ∀G : GraphInput n,(∀N∈(M.output G).support,Feasible G.edges N) ∧
          1-δ≤(M.successProbability G ε).toReal

theorem manuscript_program (ε : ℝ) (pos : 0<ε) (small : ε<1) : manuscriptProgramStatement ε pos small := by
  unfold manuscriptProgramStatement
  intro b hb
  obtain ⟨τ,t,s,e,confidence⟩:=original_weight_accuracy ε pos small
  obtain ⟨need,layout,table,circuit,bank⟩:=compiled_stream_budget hb t t.rounds
  obtain ⟨Q,R,H,K,guard,works⟩:=confidence need
  obtain ⟨store,fee,outerSpace,outerTime,readers⟩:=bank K
  obtain ⟨Z,d,L,limits⟩:=original_resource_parameters hb t t.rounds s e
  refine ⟨τ,t,s,e,Q,R,H,Z,d,L,store,fee,?_⟩
  intro n hn δ hd one h Λ T tries A r p M S
  obtain ⟨attempts,accurate⟩:=works n hn δ hd one
  obtain ⟨c,funded,_⟩:=readers n h Q s e tries hn guard attempts
  obtain ⟨rows,terms,radius⟩:=limits n h Q tries hn
  exact ⟨c,funded,rows,terms,radius,accurate⟩

end MatchingPTAS.CausalCall
