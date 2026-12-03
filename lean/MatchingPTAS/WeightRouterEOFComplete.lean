import MatchingPTAS.WeightRouterEOFResources
import MatchingPTAS.WeightRouterEOFLimits
import MatchingPTAS.WeightRouterEOFComparison
import MatchingPTAS.WeightRouterEOFReport

/-! Uniform time bounds for an entire reachable decoder call. The
original input precision occurs only on the right of the estimates. -/
namespace MatchingPTAS.WeightBlocks.ReportArrays
open Finset Resources Resources.Serial
variable {b n v : ℕ} {u:Packet b n} (a:ReportArrays u)

def terminalGates (b B n v : ℕ) :=
  let T:=b*(b+Nat.log b n+1)
  let M:=T*n
  let h:=B+2*b+2
  let k:=b+h+(b+1)+1
  let exponentCost:=T*(h*(10*(b+h))+25*k+2+10*k)
  let lookupCost:=T^2*(3*b+3*h+5)
  let sortCost:=T*(3*b)+T^2*(12*h+13)
  let merges:=lookupCost+b*(sortCost+(lookupCost+M^2*(12*v+4)))
  let w:=b+indexBits (b^b)+1+powerWidth b (B+b)
  let width:=1+n*(w+1)
  let seek:=M*(6*v+1+offerGates b (indexBits (b^b)) (B+b)+(20*w+6)*(w+w)+1+8*w)
  exponentCost+merges+(b+1)*(2*(n*(seek+(15*w+5)*width))+(20*width+6)*(width+width))

theorem terminal_circuit (hb:1<b) (hn:0<n) (B:ℕ) (G:GraphInput n) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (matching:AlwaysMatching A) (seen:u∈(packets G b A).support) (ids:n≤2^v) :
    let actual:=a.finishArrays ids
    ((actual.result.getD []).toFinset=render hb u) ∧
    (scanExponent a.keys).gates+a.preparationCost ids+actual.gates≤terminalGates b B n v ∧
    ((a.candidateRows ids).map List.length).sum≤(b+1)*n := by
  intro actual
  have full:=a.physical_render hb hn B G fit A matching seen ids
  have prep:=a.preparation hn hb G A matching seen ids (B+2*b+2) (a.actual_key_width hb B G fit A seen)
  have setup:=a.physical_limit hb hn B G fit A seen
  have labels:a.reports.length≤b*(b+Nat.log b n+1)*n:=a.reports_length ▸ all_return_sizes A matching G u seen hn hb
  have exp:=a.limit_bounded hb B G fit A seen
  have w:a.outputWidth≤b+indexBits (b^b)+1+powerWidth b (B+b):=by
    dsimp [outputWidth];rw [power_width,power_width];gcongr
  have per:offerGates b (indexBits (b^b)) a.exponentLimit≤offerGates b (indexBits (b^b)) (B+b):=by
    dsimp [offerGates];gcongr
  refine ⟨full.1,?_,a.peak_edge_rows G A matching seen ids⟩
  apply (Nat.add_le_add (Nat.add_le_add setup.2.2 prep) full.2).trans
  dsimp only [terminalGates]
  gcongr

end MatchingPTAS.WeightBlocks.ReportArrays
