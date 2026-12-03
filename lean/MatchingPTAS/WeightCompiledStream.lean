import MatchingPTAS.WeightReachedWords

noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Resources.Serial UnknownLength WeightBlocks

/-- The physically installed public words, their construction, and their
resident images are included in every copy of the two nested banks.
All numerical growth rates are fixed before the vertex set or stream. -/
theorem compiled_stream_budget {b : ℕ} {τ : ℚ} (hb : 20≤b) (t : TuningInput (b^b) τ) (I : ℕ) :
    ∃Q : ℕ,∃layout : ScoreLayout t I,∃startup : Polynomial ℕ,Nonempty (StartupTables layout startup) ∧
    ∀K,∃bankSpace bankTime space time : Polynomial ℕ,∀n h guard short terminal tries,
    0<n → Q≤guard → tries≤K*logBudget n (h+1) →
    let Λ:=logBudget n h
    let T:=publicThreshold t I n (h+1) b (t.errorCount I)
    let A:=routedFairChild t hb I n h guard T short terminal tries
    let S:=n*bankSpace.eval Λ
    ∃r : ChildReader A,RoutedChild (b:=b) A r.resident r.start r.step S (bankTime.eval (n+Λ+1)) S ∧
    ∀B (G : GraphInput n), (∀y∈G.records,recordBound B y) →
    ∀(xs : List (Record n)), (∀y∈xs,y∈G.records) → xs.length≤n*n →
      let M:=orderedMachine (by omega : 1<b) A r.resident r.start r.step
      let base:=routeStorage b B n
      let init:=PMF.pure (⟨emptyDirectory b A.core.State,base,0,base⟩ : MeteredChild _)
      let exec:=meteredRead M init (billedDispatch (by omega : 1<b) A B S r.resident r.start r.step) xs
      exec.map MeteredChild.value=M.read M.start xs ∧
      childLimit exec (n*(B+Λ)*space.eval Λ) (time.eval (n+B+Λ+1)) (n*(B+Λ)*space.eval Λ):=by
  obtain ⟨Q,layout,known⟩:=calibrated_known_budgets t I
  obtain ⟨P,sound⟩:=layout.setup_polynomial
  refine ⟨Q,layout,P,sound,?_⟩
  intro K
  obtain ⟨one,gate,build⟩:=known P K
  obtain ⟨bankS,bankW,space,time,wrapper⟩:=prepared_stream_budget hb t I one gate
  refine ⟨bankS,bankW,space,time,?_⟩
  intro n h guard short terminal tries hn hg tr
  apply wrapper n h hn guard short terminal tries
  intro N len
  obtain ⟨r,pay,_⟩:=build n h guard N tries hn hg len tr
  exact ⟨r,pay⟩

end MatchingPTAS.CausalCall
