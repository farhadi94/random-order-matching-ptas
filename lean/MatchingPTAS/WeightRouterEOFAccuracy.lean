import MatchingPTAS.WeightRouterEOFExecution

/-! The numerical router and ordered, duplicate-free terminal arrays
inherit the original accuracy guarantee on the very same output law. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength WeightBlocks
open scoped ENNReal

theorem physical_array_accuracy (ε:ℝ) (positive:0<ε) :
    let b:=max 20 ⌈11/ε⌉₊
    let hb:20≤b:=le_max_left _ _
    ∃(τ:ℚ)(t:TuningInput (b^b) τ)(Q shortRadius endRadius R H:ℕ),
      ∀n,0<n→∀δ:ℝ,0<δ→δ≤1→
      let h:=confidenceBits δ
      let a:=t.fixed n
      let T:=publicThreshold t t.rounds n (h+1) b (t.errorCount t.rounds)
      let retries:=retryExponent a.K R H 0 a.B (logBudget n (h+1))+2*(level b n h+1)
      let A:=routedFairChild t hb t.rounds n h Q T shortRadius endRadius retries
      let D:=fairEOFDecoder t hb t.rounds n h Q T shortRadius endRadius retries
      ∀(G:GraphInput n)(B v:ℕ), (∀x∈G.records,recordBound B x)→ ∀ids:n≤2^v,
      let μ:=endTables G b A D
      (∀z∈μ.support,Feasible G.edges ((z.2.finishArrays ids).result.getD []).toFinset) ∧
      1-δ≤((μ.map (fun z=>((z.2.finishArrays ids).result.getD []).toFinset)).toOuterMeasure {M|G.good ε M}).toReal := by
  intro b hb
  obtain ⟨τ,t,Q,s,e,R,H,_,_,_,accuracy⟩:=fair_accuracy ε positive
  refine ⟨τ,t,Q,s,e,R,H,?_⟩
  intro n hn δ pos small h a T retries A D G B v fit ids μ
  have dist:=(concrete_fair_eof t hb t.rounds n h Q T s e retries B v hn G fit ids).1
  refine ⟨concrete_fair_feasible t hb t.rounds n h Q T s e retries B v hn G fit ids,?_⟩
  rw [dist]
  exact ((accuracy n hn δ pos small).2 G).2

end MatchingPTAS.CausalCall
