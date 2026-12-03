import MatchingPTAS.ResourceSerialMatching
import MatchingPTAS.ResourceFrozenRules

/-! # All earlier membership tags from physical original records
Repeated vertex and weight labels are compared in their stored binary form.
The vector is evaluated one slot at a time and has exactly the source
recognition bits used when replaying and scoring actual records. -/
namespace MatchingPTAS.Resources.Serial

def recordKey {n v} (ids : n≤2^v) (B : ℕ) (r : Record n) :=
  let a:=vertexKey ids r.edge.lo
  let b:=vertexKey ids r.edge.hi
  let x:=fromNat B r.weight.num.natAbs
  let y:=fromNat B r.weight.den
  (a,b,x,y)

def recordSame {n v} (ids : n≤2^v) (B : ℕ) (x y : Record n) : WithGates Bool :=
  let a:=recordKey ids B x
  let b:=recordKey ids B y
  let l:=equal a.1 b.1;let h:=equal a.2.1 b.2.1
  let num:=equal a.2.2.1 b.2.2.1;let den:=equal a.2.2.2 b.2.2.2
  let e:=gAnd l.result h.result;let weight:=gAnd num.result den.result;let all:=gAnd e.result weight.result
  ⟨all.result,l.gates+h.gates+num.gates+den.gates+e.gates+weight.gates+all.gates⟩

theorem record_same {n v B} (ids : n≤2^v) (x y : Record n) (sx : recordBound B x) (sy : recordBound B y) :
    (recordSame ids B x y).result=decide (x=y) ∧ (recordSame ids B x y).gates=6*v+6*B+3 := by
  have lo:=vertex_eq ids x.edge.lo y.edge.lo
  have hi:=vertex_eq ids x.edge.hi y.edge.hi
  obtain ⟨num,ng⟩:=equal_spec (fromNat B x.weight.num.natAbs) (fromNat B y.weight.num.natAbs)
  obtain ⟨den,dg⟩:=equal_spec (fromNat B x.weight.den) (fromNat B y.weight.den)
  rw [fromNat_val _ _ sx.1,fromNat_val _ _ sy.1] at num
  rw [fromNat_val _ _ sx.2,fromNat_val _ _ sy.2] at den
  have L:=Bool.eq_iff_iff.mp lo.1;have H:=Bool.eq_iff_iff.mp hi.1
  simp only [vertexEq,decide_eq_true_eq] at L H
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [recordSame,recordKey,gAnd,Bool.and_eq_true,L,H,num,den,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨l,h⟩,nn,dd⟩
      have eq:=Edge.ext l h
      have signed : x.weight.num=y.weight.num:=by
        have h:=(congrArg (fun z:ℕ=>(z:ℤ)) nn)
        simpa [Int.natAbs_of_nonneg (Rat.num_pos.mpr x.positive).le,Int.natAbs_of_nonneg (Rat.num_pos.mpr y.positive).le] using h
      have weight : x.weight=y.weight:=by
        calc
          _ = (x.weight.num:ℚ)/x.weight.den:=x.weight.num_div_den.symm
          _ = (y.weight.num:ℚ)/y.weight.den:=by rw [signed,dd]
          _ = _:=y.weight.num_div_den
      cases x;cases y;simp_all
    · rintro rfl;exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  · change (vertexEq ids x.edge.lo y.edge.lo).gates+(vertexEq ids x.edge.hi y.edge.hi).gates+_+_+1+1+1=_
    simp only [recordKey,lo.2,hi.2,ng,dg];omega

def tagMember {n v} (ids : n≤2^v) (B : ℕ) (x : Record n) (rows : List (Record n)) : WithGates Bool :=
  let check:=checkAll (fun y=>let e:=recordSame ids B x y;let f:=gNot e.result;⟨f.result,e.gates+f.gates⟩) rows 0
  let yes:=gNot check.result
  ⟨yes.result,check.gates+yes.gates⟩

theorem tag_member {n v B} (ids : n≤2^v) (x : Record n) (rows : List (Record n))
    (sx : recordBound B x) (valid : ∀y∈rows,recordBound B y) :
    (tagMember ids B x rows).result=decide (x∈rows) ∧
    (tagMember ids B x rows).gates≤rows.length*(6*v+6*B+4)+1 := by
  let check:=fun y=>let e:=recordSame ids B x y;let f:=gNot e.result;WithGates.mk f.result (e.gates+f.gates)
  have each (y : Record n) (hy:y∈rows) : (check y).result=decide (x≠y) ∧ (check y).gates=6*v+6*B+4:=by
    obtain ⟨eq,cost⟩:=record_same ids x y sx (valid y hy)
    simp [check,gNot,eq,cost]
  obtain ⟨semantic,cost⟩:=check_all check rows 0 (6*v+6*B+4) (fun y hy=>(each y hy).2.le)
  constructor
  · change (!(checkAll check rows 0).result)=decide (x∈rows)
    rw [semantic];apply Bool.eq_iff_iff.mpr;simp only [Bool.not_eq_true',decide_eq_true_eq]
    by_cases hit : x∈rows
    · have nope : ¬ rows.all (fun a=>(check a).result)=true:=by
        intro h;have hb:=List.all_eq_true.mp h x hit
        rw [(each _ hit).1] at hb;simp at hb
      simp [hit,Bool.eq_false_iff.mpr nope]
    · have clear : rows.all (fun a=>(check a).result)=true:=List.all_eq_true.mpr (fun y hy=>by
        rw [(each y hy).1];exact decide_eq_true (fun he=>hit (he ▸ hy)))
      simp [hit,clear]
  · change (checkAll check rows 0).gates+1≤_
    simpa only [zero_add] using Nat.add_le_add_right cost 1

def archiveTags {n k cap v} (ids : n≤2^v) (B : ℕ) (boxes : Vector (Box (Record n) cap) k) (x : Record n) :=
  let f:=fun j : Fin k=>tagMember ids B x boxes[j.val].rows
  (Vector.ofFn (fun j=>(f j).result),∑j,(f j).gates)

theorem archive_tags {n k cap v B} (ids : n≤2^v) (boxes : Vector (Box (Record n) cap) k) (x : Record n)
    (sx : recordBound B x) (valid : ∀j : Fin k,∀y∈boxes[j.val].rows,recordBound B y) :
    (archiveTags ids B boxes x).1=knownTags boxes x ∧
    (archiveTags ids B boxes x).2≤k*(cap*(6*v+6*B+4)+1) := by
  constructor
  · apply Vector.ext;intro i hi;simp only [archiveTags,knownTags,Vector.getElem_ofFn]
    exact (tag_member ids x boxes[i].rows sx (valid ⟨i,hi⟩)).1
  · change (∑ j : Fin k,_)≤_
    calc
      _ ≤ ∑ _j : Fin k,(cap*(6*v+6*B+4)+1):=by
        apply Finset.sum_le_sum;intro j _
        exact (tag_member ids x boxes[j.val].rows sx (valid j)).2.trans (by gcongr;exact (boxes[j.val]).rows_le)
      _=_:=by simp

end MatchingPTAS.Resources.Serial
