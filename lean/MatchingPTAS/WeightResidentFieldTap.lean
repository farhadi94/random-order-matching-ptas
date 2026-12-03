import MatchingPTAS.WeightOriginalPackedPrecision
import MatchingPTAS.ResourceSerialROM

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial

theorem join_value {a b} (x:Word a) (y:Word b) : val (join x y)=val x+2^a*val y:=by
  induction x with
  |nil=>simp [join,val]
  |bit h xs ih=>simp only [join,val,pow_succ,ih];ring

private theorem word_value_unique {a:ℕ} (x y:Word a) (h:val x=val y) : x=y:=by
  induction x with
  |nil=>cases y;rfl
  |bit q xs ih=>
    cases y with
    |bit p ys=>
      have eq:q=p:=by cases q <;> cases p <;> simp_all [val,bit] <;> omega
      subst p;congr 1;apply ih
      change bit q+2*val xs=bit q+2*val ys at h;omega

def savedFields {v B:ℕ} (encoded:Word ((v+v)+(B+B))) : OriginalDigits :=
  let weights:=(splitWord (v+v) (B+B) encoded).1
  let words:=splitWord B B weights
  ⟨B,words.2,words.1⟩

theorem packed_fields {n v B} (ids:n≤2^v) (r:SmallRecord n B) :
    savedFields (v:=v) (B:=B) (fromNat _ (packRecord ids r).val)=storedDigits B r.val :=by
  let z:=fromNat B r.val.weight.den;let a:=fromNat B r.val.weight.num.natAbs
  let l:=fromNat v r.val.edge.lo.val;let h:=fromNat v r.val.edge.hi.val
  let input:=fromNat ((v+v)+(B+B)) (packRecord ids r).val
  have layout:input=join (join z a) (join h l):=by
    apply word_value_unique
    rw [show val input=(packRecord ids r).val from fromNat_val _ _ (packRecord ids r).isLt]
    simp only [join_value]
    rw [show val z=r.val.weight.den from fromNat_val _ _ r.2.2,
      show val a=r.val.weight.num.natAbs from fromNat_val _ _ r.2.1,
      show val h=r.val.edge.hi.val from fromNat_val _ _ (r.val.edge.hi.isLt.trans_le ids),
      show val l=r.val.edge.lo.val from fromNat_val _ _ (r.val.edge.lo.isLt.trans_le ids)]
    rfl
  change savedFields input=_
  rw [layout];simp only [savedFields,split_join];rfl

end MatchingPTAS.WeightBlocks
