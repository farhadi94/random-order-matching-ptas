import MatchingPTAS.WeightSerialKeys
import MatchingPTAS.WeightSerialRetire
import MatchingPTAS.ResourceSerialROM
import MatchingPTAS.ResourceSerialWide

/-! Conversion between a biased integer counter and a signed address, and
the exact exponent of a block. Every data-dependent addition, multiply,
magnitude comparison and signed selection has a gate count. -/
namespace MatchingPTAS.WeightBlocks
open Resources.Serial

structure SignedWord (w : ℕ) where
  neg : Bool
  mag : Word w

def SignedWord.read {w : ℕ} (x : SignedWord w) : ℤ :=
  if x.neg then -(val x.mag:ℤ) else val x.mag

def signedDifference {w : ℕ} (x y : Word w) :=
  let xy:=difference x y
  let yx:=difference y x
  let pick:=muxWord xy.result.2 xy.result.1 yx.result.1
  let neg:=gNot xy.result.2
  (⟨⟨neg.result,pick.result⟩,xy.gates+yx.gates+pick.gates+neg.gates⟩ : WithGates (SignedWord w))

theorem signed_difference {w : ℕ} (x y : Word w) :
    (signedDifference x y).result.read=(val x:ℤ)-val y ∧ (signedDifference x y).gates=16*w+1 := by
  have a:=difference_spec x y
  have b:=difference_spec y x
  have m:=muxWord_exact (difference x y).result.2 (difference x y).result.1 (difference y x).result.1
  constructor
  · let mag:=(muxWord (difference x y).result.2 (difference x y).result.1 (difference y x).result.1).result
    change (if !(difference x y).result.2 then -(val mag : ℤ) else (val mag : ℤ)) = _
    dsimp only [mag]
    rw [m.1];by_cases greater:val y≤val x
    · have yes:=a.1.mpr greater
      simp only [yes,Bool.not_true,if_true,Bool.false_eq_true,ite_false,a.2.1 yes];omega
    · have no:(difference x y).result.2=false:=Bool.eq_false_of_not_eq_true (fun h=>greater (a.1.mp h))
      have yes:=b.1.mpr (le_of_not_ge greater)
      simp only [no,Bool.not_false,if_true,Bool.false_eq_true,ite_false,b.2.1 yes];omega
  · change (difference x y).gates+(difference y x).gates+(muxWord _ _ _).gates+1=_
    rw [a.2.2,b.2.2,m.2];omega

def signedFromBias {w : ℕ} (code : Word w) (B : ℕ) := signedDifference code (fromNat w B)

theorem from_bias {w : ℕ} (code : Word w) (B : ℕ) (fit:B<2^w) :
    (signedFromBias code B).result.read=(val code:ℤ)-B ∧ (signedFromBias code B).gates=16*w+1 := by
  simpa [signedFromBias,fromNat_val _ _ fit] using signed_difference code (fromNat w B)

def signedExponent {b : ℕ} (k : Key b) (extra : ℕ) :=
  let aw:=keyWidth k
  let base:=fromNat b b
  let number:=fromNat aw k.2.natAbs
  let prod:=multiply base number
  let extraWidth:=indexBits (k.1.val+1+extra)
  let head:=fromNat (b+aw+extraWidth+1) (k.1.val+1+extra)
  let term:=widen (pad prod.result extraWidth)
  let sub:=signedDifference head term
  let sum:=plus head term false
  let sign:=decide (k.2<0)
  let g:=gAnd sign sub.result.neg
  let select:=muxWord sign sub.result.mag sum.result.1
  (⟨⟨g.result,select.result⟩,prod.gates+sub.gates+sum.gates+g.gates+select.gates⟩:
    WithGates (SignedWord (b+aw+extraWidth+1)))

theorem signed_exponent {b : ℕ} (k : Key b) (extra : ℕ) :
    let w:=b+keyWidth k+indexBits (k.1.val+1+extra)+1
    let y:=signedExponent k extra
    y.result.read=exponent k+extra ∧ y.gates≤keyWidth k*(10*(b+keyWidth k))+25*w+2 := by
  intro w y
  let c:=b+keyWidth k
  let v:=indexBits (k.1.val+1+extra)
  let prod:=multiply (fromNat b b) (fromNat (keyWidth k) k.2.natAbs)
  let head:=fromNat w (k.1.val+1+extra)
  let term:=widen (pad prod.result v)
  let sub:=signedDifference head term
  let sum:=plus head term false
  let neg:=decide (k.2<0)
  have pv : val prod.result=b*k.2.natAbs:=by
    rw [show val prod.result=_ from (long_product ..).1,fromNat_val _ _ b.lt_two_pow_self,fromNat_val (keyWidth k) k.2.natAbs (Nat.lt_pow_succ_log_self (b:=2) (by decide) k.2.natAbs)]
  have psmall : val prod.result<2^(c+v):=(val_lt prod.result).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hsmall : k.1.val+1+extra<2^(c+v):=(Nat.lt_pow_succ_log_self (b:=2) (by decide) _).trans_le (Nat.pow_le_pow_right (by decide) (show v≤c+v by omega))
  have hv : val head=k.1.val+1+extra:=fromNat_val _ _ (hsmall.trans_le (Nat.pow_le_pow_right (by decide) (show c+v≤w by omega)))
  have tv : val term=val prod.result:=by simp [term]
  have fit : val head+val term<2^w:=by
    change _<2^(c+v+1);rw [pow_succ,hv,tv];omega
  have raw:=plus_value head term false
  have sumv : val sum.result.1=val head+val term:=by
    change val sum.result.1+2^w*bit sum.result.2=_ at raw
    cases f:sum.result.2 <;> simp [f,bit] at raw <;> omega
  have es:=signed_difference head term
  have mux:=muxWord_exact neg sub.result.mag sum.result.1
  constructor
  · let mag:=(muxWord neg sub.result.mag sum.result.1).result
    change (if (neg && sub.result.neg) then -(val mag:ℤ) else (val mag:ℤ)) = _
    dsimp only [mag]
    rw [mux.1]
    by_cases sg:k.2<0
    · have flag:neg=true:=decide_eq_true sg
      simp only [flag,Bool.true_and,if_true]
      change sub.result.read=_
      rw [show sub.result.read=(val head:ℤ)-val term from es.1,hv,tv,pv]
      unfold exponent;push_cast
      rw [abs_of_neg sg];ring
    · have flag:neg=false:=decide_eq_false sg
      simp only [flag,Bool.false_and,Bool.false_eq_true,ite_false,sumv,hv,tv,pv]
      unfold exponent;push_cast
      rw [abs_of_nonneg (le_of_not_gt sg)];ring
  · change prod.gates+sub.gates+sum.gates+1+(muxWord _ _ _).gates≤_
    have p : prod.gates≤keyWidth k*(10*(b+keyWidth k)):= (long_product ..).2
    rw [show sub.gates=16*w+1 from es.2,show sum.gates=5*w from plus_gates ..,show (muxWord neg sub.result.mag sum.result.1).gates=4*w from mux.2]
    omega

end MatchingPTAS.WeightBlocks
