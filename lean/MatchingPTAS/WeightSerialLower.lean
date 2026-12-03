import MatchingPTAS.ResourceSerialChoose
import MatchingPTAS.ResourceSerialMatching
import MatchingPTAS.ResourceSerialROM
import MatchingPTAS.WeightDecoded

/-! Different offsets can report an edge with different rounded weights.
Scan all reported labels to obtain the exact maximum used by the decoder. -/
namespace MatchingPTAS.WeightBlocks
open Resources.Serial Finset
variable {n w v : ℕ}

def edgeSame (ids : n≤2^v) (e f : Edge n) : WithGates Bool :=
  let a:=vertexEq ids e.lo f.lo
  let z:=vertexEq ids e.hi f.hi
  let same:=gAnd a.result z.result
  ⟨same.result,a.gates+z.gates+same.gates⟩

theorem edge_same (ids : n≤2^v) (e f : Edge n) :
    (edgeSame ids e f).result=decide (e=f) ∧ (edgeSame ids e f).gates=6*v+1 := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [edgeSame,gAnd,(vertex_eq ..).1,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun h=>Edge.ext h.1 h.2,fun h=>h ▸ ⟨rfl,rfl⟩⟩
  · simp only [edgeSame,gAnd,(vertex_eq ..).2];omega

def labelValue (q : Word w×Word w) : ℚ:=(val q.1:ℚ)/val q.2
def wordRatio (q : Word w×Word w) : Fraction:=⟨w,q.1,q.2⟩

def lowerScan (ids : n≤2^v) (e : Edge n) (bits : Record n→WithGates (Word w×Word w)) :
    List (Record n)→WithGates (Word w×Word w)
  | []=>⟨(zero w,fromNat w 1),0⟩
  | r::xs=>
    let old:=lowerScan ids e bits xs
    let eq:=edgeSame ids r.edge e
    let q:=bits r
    let cmp:=atMost (wordRatio old.result) (wordRatio q.result)
    let use:=gAnd eq.result cmp.result
    let a:=muxWord use.result q.result.1 old.result.1
    let d:=muxWord use.result q.result.2 old.result.2
    ⟨(a.result,d.result),old.gates+eq.gates+q.gates+cmp.gates+use.gates+a.gates+d.gates⟩

private theorem lower_cons (r : Record n) (xs : List (Record n)) (e : Edge n) :
    WeightDecoded.lower (r::xs).toFinset e=
      if r.edge=e then max r.weight (WeightDecoded.lower xs.toFinset e) else WeightDecoded.lower xs.toFinset e:=by
  classical
  by_cases h:r.edge=e
  · simp [WeightDecoded.lower,h,filter_insert,fold_insert_idem]
  · simp [WeightDecoded.lower,h,filter_insert]

theorem lower_scan (ids : n≤2^v) (pw : 1<2^w) (e : Edge n) (bits : Record n→WithGates (Word w×Word w))
    (xs : List (Record n)) (work : ℕ)
    (valid : ∀r∈xs,let z:=bits r
      labelValue z.result=r.weight ∧ 0<val z.result.2 ∧ z.gates≤work) :
    let z:=lowerScan ids e bits xs
    labelValue z.result=WeightDecoded.lower xs.toFinset e ∧ 0<val z.result.2 ∧
      z.gates≤xs.length*(6*v+1+work+(20*w+6)*(w+w)+1+8*w) := by
  intro z
  induction xs with
  | nil=>simp [z,lowerScan,labelValue,WeightDecoded.lower,fromNat_val _ _ pw]
  | cons r xs ih=>
    let old:=lowerScan ids e bits xs
    let q:=bits r
    obtain ⟨vold,pold,cold⟩:=ih (fun x hx=>valid x (List.mem_cons_of_mem _ hx))
    obtain ⟨vnew,pnew,cnew⟩:=valid r (List.mem_cons_self ..)
    obtain ⟨eq,ec⟩:=edge_same ids r.edge e
    obtain ⟨cmp,cc⟩:=compare_fraction (wordRatio old.result) (wordRatio q.result) pold pnew
    change (atMost _ _).result=decide (labelValue old.result≤labelValue q.result) at cmp
    change (atMost _ _).gates≤(20*w+6)*(w+w) at cc
    let use:=gAnd (edgeSame ids r.edge e).result (atMost (wordRatio old.result) (wordRatio q.result)).result
    have choose : use.result=true ↔ r.edge=e ∧ WeightDecoded.lower xs.toFinset e≤r.weight:=by
      simp only [use,gAnd,eq,cmp,Bool.and_eq_true,decide_eq_true_eq]
      rw [show labelValue old.result=_ from vold,show labelValue q.result=_ from vnew]
    have out : z.result=if use.result then q.result else old.result:=by
      change ((muxWord use.result _ _).result,(muxWord use.result _ _).result)=_
      simp only [(muxWord_exact ..).1]
      cases use.result <;> rfl
    refine ⟨?_,?_,?_⟩
    · rw [out,lower_cons]
      by_cases h:r.edge=e
      · rw [if_pos h]
        by_cases keep:WeightDecoded.lower xs.toFinset e≤r.weight
        · rw [if_pos (choose.mpr ⟨h,keep⟩),max_eq_left keep];exact vnew
        · rw [if_neg (fun x=>keep (choose.mp x).2),max_eq_right (le_of_not_ge keep)];exact vold
      · rw [if_neg h,if_neg (fun x=>h (choose.mp x).1)];exact vold
    · rw [out];split <;> assumption
    · change old.gates+(edgeSame ids r.edge e).gates+q.gates+(atMost _ _).gates+use.gates+
        (muxWord use.result _ _).gates+(muxWord use.result _ _).gates≤_
      rw [ec,(muxWord_exact ..).2,(muxWord_exact ..).2,List.length_cons,Nat.succ_mul xs.length]
      change old.gates+(6*v+1)+q.gates+(atMost (wordRatio old.result) (wordRatio q.result)).gates+1+4*w+4*w≤_
      change old.gates≤_ at cold
      change q.gates≤_ at cnew
      omega

end MatchingPTAS.WeightBlocks
