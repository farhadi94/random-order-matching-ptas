import MatchingPTAS.WeightRouterPhysicalFinish
import MatchingPTAS.WeightOriginalRawScore
import MatchingPTAS.WeightRawPreparationPeak

/-! Decode each selected horizon, merge block matchings using edge
identifiers, and read the true numerator and denominator from the retained
width-H register fields. Only the observed H is passed to this routine. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength Finset
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

theorem fused_lengths (ids:n≤2^v) (table:List (Key b×List (Record n))) :
    ∀es∈(fusedPreparation ids table).result,es.length≤n := by
  intro es member
  simp only [fusedPreparation,List.mem_cons,List.mem_map] at member
  rcases member with rfl | ⟨job,⟨i,_,rfl⟩,rfl⟩
  · simp
  · exact greedy_register_edges ids _

def packedFinish (f:ReturnSource D (b^b)) (reader:JobReader f) (ids:n≤2^v) (H:ℕ)
    (s:OrderedDirectory b A.core.State×List (Record n)) : MeteredChild (Finset (Edge n)) :=
  let raw:=readReports f reader ids s.1
  let rows:=fusedPreparation ids raw.result
  let win:=packedOriginalScore ids (storedDigits H) s.2 rows.result
  let move:=ReportArrays.trafficBound b n*ReportArrays.transferWidth b H n v+trueTableTraffic b n H v s.2.length
  ⟨(win.run.result.getD []).toFinset,(v+v+1)*n,raw.gates+rows.gates+win.run.gates+move,
    finishBits b H n v f.radiusLimit f.rowsLimit s.2.length reader.scratch+win.peak⟩

theorem packed_keeps_workspace (f:ReturnSource D (b^b)) (reader:JobReader f) (ids:n≤2^v) (H:ℕ)
    (s:OrderedDirectory b A.core.State×List (Record n)) :
    (physicalFinish f reader ids H s).peak≤(packedFinish f reader ids H s).peak:=Nat.le_add_right ..

theorem packed_finish_cost (f:ReturnSource D (b^b)) (reader:JobReader f) (ids:n≤2^v) (hn:0<n)
    (H:ℕ) (s:OrderedDirectory b A.core.State×List (Record n)) (fit:∀r∈s.2,recordBound H r) :
    let z:=packedFinish f reader ids H s
    let old:=physicalFinish f reader ids H s
    z.value=old.value ∧ z.work≤old.work+4*(s.2.length+1)*(H+1)^2 ∧ z.peak≤4*(old.peak+H+1) := by
  intro z old
  let raw:=readReports f reader ids s.1
  let ls:=(fusedPreparation ids raw.result).result
  let win:=packedOriginalScore ids (storedDigits H) s.2 ls
  let native:=rawOriginalScore ids s.2 ls
  have score:=packed_raw_score ids H s.2 ls fit
  change win.run.result=native.result ∧ win.run.gates≤native.gates+s.2.length*(H*(2*(H+2)+3)) at score
  have mem:=packed_score_peak ids hn H s.2 ls fit (fused_lengths ids raw.result)
  change win.peak≤32*(1+n*(H+2))+6*v+64 at mem
  have merged:=fused_raw_preparation ids raw.result
  let scratch:=finishBits b H n v f.radiusLimit f.rowsLimit s.2.length reader.scratch
  have elem : 6*v≤listScratchBits n v (b^b) f.radiusLimit f.rowsLimit:=by
    have room:1≤n+f.rowsLimit+f.radiusLimit^2+1:=by omega
    have key:v≤2*v+1:=by omega
    have main:=Nat.mul_le_mul (Nat.mul_le_mul_left 6 key) room
    rw [Nat.mul_one] at main
    dsimp only [listScratchBits];omega
  have budget:win.peak≤scratch:=by dsimp only [scratch,finishBits];omega
  have coeff: H*(2*(H+2)+3)≤4*(H+1)^2:=by nlinarith only [Nat.zero_le (H*H)]
  have extend:=Nat.mul_le_mul (Nat.le_succ s.2.length) coeff
  have extra:s.2.length*(H*(2*(H+2)+3))≤4*(s.2.length+1)*(H+1)^2:=
    extend.trans_eq (by rw [Nat.succ_eq_add_one];ring)
  have prep:(rawPreparation ids raw.result).result=ls:=(congrArg WithGates.result merged).symm
  have plates:(rawPreparation ids raw.result).gates=(fusedPreparation ids raw.result).gates:=(congrArg WithGates.gates merged).symm
  dsimp only [z,old,packedFinish,physicalFinish]
  change (win.run.result.getD []).toFinset=_ ∧ _ ∧ scratch+win.peak≤4*(scratch+H+1)
  simp only [show (readReports f reader ids s.1)=raw from rfl,prep,plates]
  constructor
  · exact congrArg (fun x : Option (List (Edge n))=>(x.getD []).toFinset) score.1
  · constructor
    · have scalar:=score.2.trans (Nat.add_le_add_left extra native.gates)
      change raw.gates+_+win.run.gates+_≤raw.gates+_+native.gates+_+_
      omega
    · omega

end MatchingPTAS.WeightBlocks
