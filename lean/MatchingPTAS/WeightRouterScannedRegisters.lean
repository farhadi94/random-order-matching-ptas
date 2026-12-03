import MatchingPTAS.WeightRouterScannedPath
import MatchingPTAS.WeightRouterFairReaders

/-! The attribute map reads each physical slot once in directory order.
A leading presence bit and a terminator separate the variable-length
lists, so the scan does not need to compare keys or recover a slot by key. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength WeightSparseBank
variable {b n v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

theorem gathered_directory (r:ResidentPlan D) (sc:ResidentScan r) (z:OrderedDirectory b A.core.State) :
    sectionsOn r sc z=(materialize z.erase z.keys (fun k h=>List.mem_toFinset.mpr h)).flatMap
      (fun q=>sc.sections q.2):=by
  simp only [sectionsOn,materialize,List.flatMap_map,Function.comp_def];rfl

def scannedSection (v W:ℕ) (xs:List (Record n)) :=
  xs.flatMap (recordLayout v (indexBits W))++
    xs.flatMap (fun x=>highBits (fromNat v x.edge.lo.val)++highBits (fromNat v x.edge.hi.val))++[false]

theorem scanned_section (v W:ℕ) (xs:List (Record n)) :
    (scannedSection v W xs).length=xs.length*(4*v+2*indexBits W+1)+1:=by
  have ids:(xs.flatMap (fun x=>highBits (fromNat v x.edge.lo.val)++highBits (fromNat v x.edge.hi.val))).length=xs.length*(2*v):=by
    induction xs with
    |nil=>simp
    |cons x xs ih=>simp only [List.flatMap_cons,List.length_append,high_length,ih,List.length_cons,Nat.succ_mul];omega
  simp only [scannedSection,List.length_append,record_layout,ids,List.length_singleton]
  ring

def directoryStreamBits (r:ResidentPlan D) (sc:ResidentScan r) (z:OrderedDirectory b A.core.State) (v:ℕ) :=
  (sectionsOn r sc z).flatMap (scannedSection v (b^b))

theorem physical_scan_registers (r:ResidentPlan D) (sc:ResidentScan r) (z:OrderedDirectory b A.core.State) (v:ℕ) :
    (directoryStreamBits r sc z v).length≤(gather r sc z v).gates:=by
  let ss:=sectionsOn r sc z
  have walk (ys:List (List (Record n))):
      (ys.flatMap (scannedSection v (b^b))).length=ys.flatten.length*(4*v+2*indexBits (b^b)+1)+ys.length:=by
    induction ys with
    |nil=>simp
    |cons xs xss ih=>simp only [List.flatMap_cons,List.length_append,List.flatten_cons,List.length_cons,scanned_section,ih,Nat.add_mul];omega
  have hh:1≤headerUnit b n v sc.headers:=by dsimp [headerUnit];omega
  have total:ss.length≤(z.keys.length+ss.length+1)*headerUnit b n v sc.headers:=by
    have t:=Nat.mul_le_mul_left (z.keys.length+ss.length+1) hh
    omega
  have copy:=Nat.mul_le_mul_left ss.flatten.length (show 4*v+2*indexBits (b^b)+1≤gatherUnit b v by dsimp [gatherUnit];omega)
  change (ss.flatMap (scannedSection v (b^b))).length≤(z.keys.length+ss.length+1)*headerUnit b n v sc.headers+ss.flatten.length*gatherUnit b v
  rw [walk];omega

end MatchingPTAS.WeightBlocks
