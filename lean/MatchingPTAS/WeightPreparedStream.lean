import MatchingPTAS.WeightBilledBudget

noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Resources.Serial UnknownLength WeightBlocks WeightSparseBank

/-- The random states and the gate/space charges refer to one run of
the whole horizon bank on the original input. One choice of bank
serves every prefix and every input-label precision bound. -/
theorem prepared_stream_budget {b : ℕ} {τ : ℚ} (hb : 20≤b) (t : TuningInput (b^b) τ) (I : ℕ)
    (knownSpace knownTime : Polynomial ℕ) :
    ∃bankSpace bankTime space time : Polynomial ℕ,∀n h,0<n →
    ∀Q short terminal tries,
    let Λ:=logBudget n h
    let x:=n+Λ+1
    let T:=publicThreshold t I n (h+1) b (t.errorCount I)
    let big:=fun N=>t.fairLabeled I n (h+1) Q N tries inputUnits
    (∀N,N≤n^2 → ∃r : ChildReader (big N),RoutedChild (b:=b) _ r.resident r.start r.step
      (n*knownSpace.eval Λ) (knownTime.eval x) (n*knownSpace.eval Λ)) →
    let A:=routedFairChild t hb I n h Q T short terminal tries
    let S:=n*bankSpace.eval Λ
    ∃r : ChildReader A,RoutedChild (b:=b) A r.resident r.start r.step S (bankTime.eval x) S ∧
    ∀B (G : GraphInput n), (∀y∈G.records,recordBound B y) →
    ∀(xs : List (Record n)), (∀y∈xs,y∈G.records) → xs.length≤n*n →
      let M:=orderedMachine (by omega : 1<b) A r.resident r.start r.step
      let fixed:=routeStorage b B n
      let init:=PMF.pure (⟨emptyDirectory b A.core.State,fixed,0,fixed⟩ : MeteredChild _)
      let run:=meteredRead M init (billedDispatch (by omega : 1<b) A B S r.resident r.start r.step) xs
      run.map MeteredChild.value=M.read M.start xs ∧
      childLimit run (n*(B+Λ)*space.eval Λ) (time.eval (n+B+Λ+1)) (n*(B+Λ)*space.eval Λ):=by
  obtain ⟨ss,sw,bank⟩:=prepared_family_budget hb t I knownSpace knownTime
  obtain ⟨space,time,outer⟩:=billed_stream_budget (b:=b) (by omega) ss sw
  refine ⟨ss,sw,space,time,?_⟩
  intro n h hn Q short terminal tries Λ x T big supplied A S
  obtain ⟨r,valid⟩:=bank n h hn Q short terminal tries supplied
  exact ⟨r,valid,fun B G bounded=>outer n h B hn G bounded A r valid⟩

end MatchingPTAS.CausalCall
