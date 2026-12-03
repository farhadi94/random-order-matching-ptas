import MatchingPTAS.ResourceSerialMatching
import MatchingPTAS.WeightMergeOrder

/-! A scan of the retained endpoints implements the greedy merge for
one offset. Its four equality tests also handle duplicate input edges. -/
namespace MatchingPTAS.WeightBlocks
open Finset Resources Resources.Serial

def apart {n v} (ids : n≤2^v) (e f : Edge n) : WithGates Bool :=
  let ll:=vertexEq ids e.lo f.lo
  let lh:=vertexEq ids e.lo f.hi
  let hl:=vertexEq ids e.hi f.lo
  let hh:=vertexEq ids e.hi f.hi
  let left:=gOr ll.result lh.result
  let right:=gOr hl.result hh.result
  let any:=gOr left.result right.result
  let yes:=gNot any.result
  ⟨yes.result,ll.gates+lh.gates+hl.gates+hh.gates+left.gates+right.gates+any.gates+yes.gates⟩

theorem apart_spec {n v} (ids : n≤2^v) (e f : Edge n) :
    (apart ids e f).result=decide (Disjoint (WeightModel.ends e) (WeightModel.ends f)) ∧
      (apart ids e f).gates=12*v+4 := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp [apart,gNot,gOr,(vertex_eq ..).1,WeightModel.ends,Finset.disjoint_left]
  · simp only [apart,(vertex_eq ..).2,gOr,gNot]
    omega

def greedyScan {n v} (ids : n≤2^v) : List (Edge n)→WithGates (List (Edge n))
  | []=>⟨[],0⟩
  | e::xs=>
    let previous:=greedyScan ids xs
    let free:=checkAll (apart ids e) previous.result 0
    ⟨if free.result then e::previous.result else previous.result,previous.gates+free.gates⟩

theorem greedy_scan {n v} (ids : n≤2^v) (xs : List (Edge n)) :
    (greedyScan ids xs).result.toFinset=WeightMerge.greedy WeightModel.ends xs ∧
    (greedyScan ids xs).result.length≤xs.length ∧
    (greedyScan ids xs).gates≤xs.length^2*(12*v+4) := by
  induction xs with
  | nil=>simp [greedyScan,WeightMerge.greedy]
  | cons e xs ih=>
    let old:=greedyScan ids xs
    let free:=checkAll (apart ids e) old.result 0
    obtain ⟨checked,work⟩:=check_all (apart ids e) old.result 0 (12*v+4)
      (fun f _=>(apart_spec ids e f).2.le)
    have semantic : free.result=true ↔ ∀f∈WeightMerge.greedy WeightModel.ends xs,Disjoint (WeightModel.ends e) (WeightModel.ends f):=by
      rw [←ih.1]
      simp only [free,checked,List.all_eq_true,(apart_spec ..).1,decide_eq_true_eq,List.mem_toFinset]
      rfl
    have upper : old.gates+free.gates≤(e::xs).length^2*(12*v+4):=by
      have oldLen:=Nat.mul_le_mul_right (12*v+4) ih.2.1
      have total:=Nat.add_le_add ih.2.2 (work.trans (by simpa only [Nat.zero_add] using oldLen))
      apply total.trans
      rw [←Nat.add_mul,List.length_cons];gcongr;nlinarith
    refine ⟨?_,?_,upper⟩
    · change (if free.result then e::old.result else old.result).toFinset=_
      by_cases ok:free.result=true
      · rw [WeightMerge.greedy,if_pos (semantic.mp ok),if_pos ok,List.toFinset_cons,show old.result.toFinset=_ from ih.1]
      · rw [WeightMerge.greedy,if_neg (fun h=>ok (semantic.mpr h)),if_neg ok]
        exact ih.1
    · change (if free.result then e::old.result else old.result).length≤xs.length+1
      split <;> simp [old,ih.2.1,ih.2.1.trans (Nat.le_succ _)]

end MatchingPTAS.WeightBlocks
