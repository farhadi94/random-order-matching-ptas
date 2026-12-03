import MatchingPTAS.WeightRouterSigned
import MatchingPTAS.WeightRouterScan
import Mathlib.Data.List.Sort

/-! Offsets are filtered in a linear scan. Within each offset, insertion
sort orders the short array of signed block identifiers. The child
matching arrays themselves are traversed in their original row order. -/
namespace MatchingPTAS.WeightBlocks
open Resources.Serial
variable {b : ℕ}

def belowKey (k l : Key b) := k.2≤l.2
instance belowKeyDec : DecidableRel (belowKey (b:=b)):=fun k l=>(inferInstance : Decidable (k.2≤l.2))
private instance : Std.Total (belowKey (b:=b)):=⟨fun a z=>le_total a.2 z.2⟩
private instance : IsTrans (Key b) belowKey:=⟨fun _ _ _=>le_trans⟩

def signedBelow (k l : Key b) :=
  let w:=max (keyWidth k) (keyWidth l)
  let x:=fromNat w k.2.natAbs
  let y:=fromNat w l.2.natAbs
  let a:=difference x y
  let c:=difference y x
  let sx:=decide (k.2<0)
  let sy:=decide (l.2<0)
  let neg:=muxBit sy a.result.2 true
  let pos:=muxBit sy false c.result.2
  let dec:=muxBit sx neg.result pos.result
  (⟨dec.result,a.gates+c.gates+neg.gates+pos.gates+dec.gates⟩ : WithGates Bool)

theorem signed_below (k l : Key b) : (signedBelow k l).result=decide (belowKey k l) ∧
    (signedBelow k l).gates=12*(max (keyWidth k) (keyWidth l))+12 := by
  let w:=max (keyWidth k) (keyWidth l)
  let x:=fromNat w k.2.natAbs
  let y:=fromNat w l.2.natAbs
  have fit (j : Key b) (small:keyWidth j≤w) : val (fromNat w j.2.natAbs)=j.2.natAbs:=
    fromNat_val _ _ ((Nat.lt_pow_succ_log_self (b:=2) (by decide) _).trans_le (Nat.pow_le_pow_right (by decide) small))
  have vx:val x=k.2.natAbs:=fit _ (le_max_left ..)
  have vy:val y=l.2.natAbs:=fit _ (le_max_right ..)
  have a:=difference_spec x y
  have c:=difference_spec y x
  have ca : (difference x y).result.2=decide (l.2.natAbs≤k.2.natAbs):=Bool.eq_iff_iff.mpr (by simpa only [vx,vy,decide_eq_true_eq] using a.1)
  have cc : (difference y x).result.2=decide (k.2.natAbs≤l.2.natAbs):=Bool.eq_iff_iff.mpr (by simpa only [vx,vy,decide_eq_true_eq] using c.1)
  constructor
  · change (muxBit (decide (k.2<0)) (muxBit (decide (l.2<0)) (difference x y).result.2 true).result
      (muxBit (decide (l.2<0)) false (difference y x).result.2).result).result=decide (k.2≤l.2)
    rw [ca,cc]
    by_cases sk:k.2<0 <;> by_cases sl:l.2<0 <;> simp [muxBit,gAnd,gOr,gNot,sk,sl] <;> omega
  · change (difference x y).gates+(difference y x).gates+4+4+4=_
    rw [a.2.2,c.2.2];dsimp [w];omega

def insertKey (k:Key b) : List (Key b)→WithGates (List (Key b))
  | []=>⟨[k],0⟩
  | l::ls=>
    let cmp:=signedBelow k l
    if cmp.result then ⟨k::l::ls,cmp.gates+1⟩ else
      let tail:=insertKey k ls
      ⟨l::tail.result,cmp.gates+1+tail.gates⟩

theorem key_insert (k:Key b) (ks:List (Key b)) (w:ℕ) (a:keyWidth k≤w) (bounded:∀l∈ks,keyWidth l≤w) :
    (insertKey k ks).result=ks.orderedInsert belowKey k ∧ (insertKey k ks).gates≤ks.length*(12*w+13):=by
  induction ks with
  | nil=>exact ⟨rfl,Nat.zero_le _⟩
  | cons l ls ih=>
    have tail:=ih (fun t h=>bounded t (List.mem_cons_of_mem _ h))
    have cmp:=signed_below k l
    have step:(signedBelow k l).gates+1≤12*w+13:=by
      rw [cmp.2];have h:=max_le a (bounded l List.mem_cons_self);omega
    by_cases h:belowKey k l
    · simp only [insertKey,cmp.1,decide_eq_true h,if_true,List.orderedInsert_cons_of_le belowKey ls h,true_and,List.length_cons,Nat.succ_mul (n:=ls.length) (m:=12*w+13)]
      exact step.trans (Nat.le_add_left ..)
    · simp only [insertKey,cmp.1,decide_eq_false h,Bool.false_eq_true,if_false,List.orderedInsert_of_not_le belowKey ls h,tail.1,true_and,List.length_cons,Nat.succ_mul (n:=ls.length) (m:=12*w+13)]
      omega

def sortBandKeys : List (Key b)→WithGates (List (Key b))
  | []=>⟨[],0⟩
  | k::ks=>
    let rest:=sortBandKeys ks
    let add:=insertKey k rest.result
    ⟨add.result,rest.gates+add.gates⟩

theorem band_sort (ks:List (Key b)) (w:ℕ) (bounded:∀k∈ks,keyWidth k≤w) :
    (sortBandKeys ks).result=ks.insertionSort belowKey ∧ (sortBandKeys ks).gates≤ks.length^2*(12*w+13) := by
  induction ks with
  | nil=>exact ⟨rfl,Nat.zero_le _⟩
  | cons k ks ih=>
    let rest:=sortBandKeys ks
    have tail:=ih (fun l m=>bounded l (List.mem_cons_of_mem _ m))
    have same:rest.result.Perm ks:=tail.1 ▸ List.perm_insertionSort _ ks
    have next:=key_insert k rest.result w (bounded k List.mem_cons_self) (fun l h=>bounded l (List.mem_cons_of_mem _ (same.mem_iff.mp h)))
    refine ⟨next.1.trans (congrArg (List.orderedInsert belowKey k) tail.1),?_⟩
    change rest.gates+(insertKey k rest.result).gates≤_
    rw [same.length_eq] at next
    apply (Nat.add_le_add tail.2 next.2).trans
    rw [←Nat.add_mul,List.length_cons];gcongr;nlinarith

def offsetTest (i : Fin b) (k : Key b) := equal (fromNat b i.val) (fromNat b k.1.val)
theorem offset_test (i:Fin b) (k:Key b) : (offsetTest i k).result=decide (k.1=i) ∧ (offsetTest i k).gates=3*b:=by
  have a:=equal_spec (fromNat b i.val) (fromNat b k.1.val)
  refine ⟨Bool.eq_iff_iff.mpr ?_,a.2⟩
  change (equal _ _).result=true ↔ _
  rw [a.1,fromNat_val _ _ (i.isLt.trans b.lt_two_pow_self),fromNat_val _ _ (k.1.isLt.trans b.lt_two_pow_self),decide_eq_true_eq]
  exact ⟨fun e=>Fin.ext e.symm,fun e=>congrArg Fin.val e.symm⟩

def keyOrder (ids:List (Key b)) (i:Fin b) :=
  let bucket:=gateFilter (offsetTest i) ids
  let sorted:=sortBandKeys bucket.result
  (⟨sorted.result,bucket.gates+sorted.gates⟩ : WithGates (List (Key b)))

theorem key_order (ids:List (Key b)) (i:Fin b) (w:ℕ) (bounded:∀k∈ids,keyWidth k≤w) :
    let z:=keyOrder ids i
    let ks:=ids.filter (fun k=>k.1=i)
    z.result.Perm ks ∧ z.result.Pairwise (fun x y=>x.2≤y.2) ∧
      z.gates≤ ids.length*(3*b)+ids.length^2*(12*w+13) := by
  intro z ks
  let bucket:=gateFilter (offsetTest i) ids
  have gar:=gate_filter (offsetTest i) ids (3*b) (fun k _=>(offset_test i k).2.le)
  have pass:bucket.result=ks:=gar.1.trans (List.filter_congr (fun k _=>(offset_test i k).1))
  have sorted:=band_sort bucket.result w (fun k h=>bounded k (List.mem_filter.mp (pass ▸ h)).1)
  have actual:z.result=ks.insertionSort belowKey:=sorted.1.trans (congrArg (List.insertionSort belowKey) pass)
  have len:bucket.result.length≤ ids.length:=pass ▸ List.length_filter_le _ _
  refine ⟨actual ▸ List.perm_insertionSort _ _,actual ▸ List.pairwise_insertionSort _ _,?_⟩
  exact Nat.add_le_add gar.2 (sorted.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left len 2)))

end MatchingPTAS.WeightBlocks
