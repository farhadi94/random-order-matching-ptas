import MatchingPTAS.WeightScanCost
import MatchingPTAS.WeightOriginalOrderExecution

/-! This is the execution on uniformly permuted original input words.
The constants are fixed across graphs, input precisions, and orders.
All cost and output assertions concern this single computation. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength WeightSparseBank
variable {n b : ℕ} {A : Labeled n} {D : ChildArrayDecoder A}

def runOriginalProgram (hb : 1<b) (r : ResidentPlan D) (sc : ResidentScan r) (f : ReturnSource D (b^b)) (reader : JobReader f)
    {v : ℕ} (ids : n≤2^v) (B S : ℕ) (c : ChildReader A) :=
  finishOriginalWords hb r sc ids B S c (physicalFinish f reader ids B)

theorem executed_program {b : ℕ} (hb : 1<b) (L Z d : ℕ) (store fee readSpace readTime gather : Polynomial ℕ) :
    ∃space time : Polynomial ℕ,∀n h,0<n →
    let v:=logBudget n h
    let S:=n*store.eval v
    ∀(A : Labeled n) (D : ChildArrayDecoder A) (r : ResidentPlan D) (sc : ResidentScan r) (f : ReturnSource D (b^b))
      (c : ChildReader A) (reader : JobReader f) (ids : n≤2^v),
      AlwaysMatching A → RoutedChild (b:=b) A c.resident c.start c.step S (fee.eval (n+v+1)) S →
      routedLimit b n*r.limit≤Z*n*v^d → f.rowsLimit≤Z*n*v^d → f.radiusLimit≤L →
      (∀B,reader.work ≤ readTime.eval (n+B+v+1)) → reader.scratch ≤ n*readSpace.eval v →
      gatherLimit b n v sc.headers (routedLimit b n*r.limit)+gatherUnit b v ≤ n*gather.eval v →
      ∀(G : GraphInput n) (encode : Record n → InputFraction n) (B : ℕ),
      (∀x∈G.records,(encode x).width≤B) → (∀x∈G.records,(encode x).record=x) →
      let out:=uniformInputRun G encode (runOriginalProgram hb r sc f reader ids B S c)
      out.map MeteredChild.value=(originalRouter hb r).output G ∧
      ∀z∈out.support,z.work≤time.eval (n+B+v+1) ∧ z.peak≤n*(B+v)*space.eval v := by
  obtain ⟨s,t,budgets⟩:=scan_program_cost hb L Z d store fee readSpace readTime gather
  refine ⟨s,t,?_⟩
  intro n h hn v S A D r sc f c reader ids valid funded table rows radius gates area scanFee G encode B width value out
  let T:=routedLimit b n*r.limit
  let work:=finishWorkLimit b n B v f.radiusLimit f.rowsLimit T reader.work
  let peak:=finishBits b B n v f.radiusLimit f.rowsLimit T reader.scratch
  have fits (x) (hx:x∈G.records) : recordBound B x:=value x hx ▸ (encode x).fits B (width x hx)
  apply uniform_input_run
  intro xs ord
  have room : xs.length≤n*n:=(G.uniformOrder_support xs).mp ord |>.length_eq.le.trans (by simpa [records_card] using edge_count_cap G)
  have final:=finish_on_run hb hn r f reader ids G B fits c.resident c.start c.step S (fee.eval (n+v+1)) S funded valid xs ord
  have per:=one_original_order hb hn r sc ids G encode B S (fee.eval (n+v+1)) width value c funded valid xs ord
    (physicalFinish f reader ids B) work peak (fun z hz=>⟨(final z hz).1,(final z hz).2.1,(final z hz).2.2.1⟩)
  obtain ⟨mem,cpu⟩:=budgets n h B T f.rowsLimit f.radiusLimit xs.length reader.work reader.scratch (gatherLimit b n v sc.headers T) (gatherUnit b v) hn room table rows radius (gates B) area scanFee
  exact ⟨per.1,fun z hz=>⟨((per.2 z hz).1).trans cpu,((per.2 z hz).2).trans mem⟩⟩

end MatchingPTAS.WeightBlocks
