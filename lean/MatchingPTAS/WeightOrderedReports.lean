import MatchingPTAS.WeightOrderedStream
import MatchingPTAS.WeightRouterEOFExecution

/-! The terminal decoder reads exactly the key order carried by the
metered stream. Both the decoded packet and its concrete row ordering
have the joint law of the numerical terminal report. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength WeightSparseBank Resources

def finalRows {n b : ℕ} {A : Labeled n} (D : ChildArrayDecoder A) (s : OrderedDirectory b A.core.State) :
    Σu : Packet b n,ReportArrays u := ⟨storedPacket D s.erase,storedArrays D s.erase s.keys⟩

theorem ordered_report_law {n b : ℕ} (hb : 1<b) (hn : 0<n) (G : GraphInput n) (A : Labeled n)
    (D : ChildArrayDecoder A) (B : ℕ) (fit : ∀x∈G.records,recordBound B x)
    (resident : A.core.State → ℕ) (initial : PMF (MeteredChild A.core.State))
    (advance : A.core.State → Record n → PMF (MeteredChild A.core.State))
    (S W P : ℕ) (child : RoutedChild (b:=b) A resident initial advance S W P) :
    let M:=orderedMachine hb A resident initial advance
    G.uniformOrder.bind (fun q=>(M.read M.start q).map (finalRows D))=endTables G b A D := by
  intro M
  apply on_support_public
  intro xs hx
  have perm:=(G.uniformOrder_support xs).mp hx
  have origin (x) (h:x∈xs) : x∈G.records:=Finset.mem_toList.mp (perm.mem_iff.mp h)
  have count : xs.length≤n*n:=perm.length_eq.le.trans (by simpa [records_card] using edge_count_cap G)
  obtain ⟨projection,order⟩:=ordered_stream hb G A resident initial advance S W P child xs origin count
  let run:=M.read M.start xs
  let keys:=(routeInput b xs).keys
  let decode:=fun s : State (Key b) A.core.State=>(⟨storedPacket D s,storedArrays D s keys⟩ : Σu : Packet b n, ReportArrays u)
  have restricted : run.map (finalRows D)=run.map (decode ∘ OrderedDirectory.erase):=by
    apply on_support_public
    intro s hs
    apply congrArg PMF.pure
    dsimp only [finalRows,Function.comp_apply,decode]
    rw [(order s hs).1]
  let project:=PMF.map_comp (p:=run) OrderedDirectory.erase decode
  rw [physical_weight_run hb hn A B xs (fun x h=>fit x (origin x h)),PMF.map_comp]
  exact restricted.trans (project.symm.trans (congrArg (PMF.map decode) projection))

end MatchingPTAS.WeightBlocks
