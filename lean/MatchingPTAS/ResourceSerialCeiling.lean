import MatchingPTAS.ResourceSerialDyadic
import MatchingPTAS.ResourceSerialGCD

namespace MatchingPTAS.Resources.Serial
open Concentration

theorem ceiling_parts (a d q r : ℕ) (hd:0<d) (eu:q*d+r=a) (small:r<d) :
    ⌈(a:ℚ)/(d:ℚ)⌉₊=q+(if r=0 then 0 else 1) := by
  have den : (0:ℚ)<d:=by exact_mod_cast hd
  by_cases h:r=0
  · have eq : (a:ℚ)/(d:ℚ)=(q:ℚ):=(div_eq_iff den.ne').mpr (by exact_mod_cast (show a=q*d by omega))
    simp [eq,h]
  · have low : q<⌈(a:ℚ)/(d:ℚ)⌉₊:=Nat.lt_ceil.mpr ((lt_div_iff₀ den).mpr (by exact_mod_cast (show q*d<a by omega)))
    have high : ⌈(a:ℚ)/(d:ℚ)⌉₊≤q+1:=Nat.ceil_le.mpr ((div_le_iff₀ den).mpr (by
      exact_mod_cast (show a≤(q+1)*d by rw [Nat.add_mul];omega)))
    simp [h];omega

def doubleCeil {w} (a d : Word w) :=
  let qr:=divide d a
  let test:=difference (zero w) qr.result.2
  let add:=plus (widen qr.result.1) (fromNat (w+1) 1) false
  let q:=muxWord test.result.2 (widen qr.result.1) add.result.1
  WithGates.mk (Word.bit false q.result) (qr.gates+test.gates+add.gates+q.gates)

theorem double_ceiling {w} (a d : Word w) (positive:0<val d) :
    val (doubleCeil a d).result=2*⌈(val a:ℚ)/(val d:ℚ)⌉₊ ∧
      (doubleCeil a d).gates≤w*(6*(w+1))+6*w+9*(w+1) := by
  let qr:=divide d a
  let t:=difference (zero w) qr.result.2
  let incr:=plus (widen qr.result.1) (fromNat (w+1) 1) false
  obtain ⟨eu,rem,g⟩:=divide_spec d positive a
  change val qr.result.1*val d+val qr.result.2=val a at eu
  change val qr.result.2<val d at rem
  have ceil:=ceiling_parts _ _ _ _ positive eu rem
  obtain ⟨tst,_,c⟩:=difference_spec (zero w) qr.result.2
  obtain ⟨ev,cost⟩:=muxWord_exact t.result.2 (widen qr.result.1) incr.result.1
  have one:1<(2:ℕ)^(w+1):=by rw [pow_succ];have:=Nat.two_pow_pos w;omega
  have add : val incr.result.1=val qr.result.1+1:=by
    have h:=val_lt qr.result.1
    have room:val (widen qr.result.1)+val (fromNat (w+1) 1)<2^(w+1):=by
      rw [widen_val,fromNat_val _ _ one,pow_succ];omega
    simpa only [incr,noCarry _ _ room,widen_val,fromNat_val _ _ one]
  constructor
  · change val (Word.bit false (muxWord t.result.2 (widen qr.result.1) incr.result.1).result)=_
    simp only [val,bit,Bool.false_eq_true,↓reduceIte,zero_add,ev,ceil]
    by_cases h:val qr.result.2=0
    · have yes:t.result.2=true:=tst.mpr (by simp [h]);simp [h,yes,widen_val]
    · have no:t.result.2=false:=Bool.eq_false_iff.mpr (fun yes=>h (by simpa [val_zero] using tst.mp yes))
      simp [h,no,add]
  · change qr.gates+t.gates+incr.gates+_≤_
    change qr.gates=_ at g;change t.gates=_ at c
    rw [g,c,show incr.gates=5*(w+1) from plus_gates ..,cost];omega

def rateRegister {w} (M : ℕ) (n d : Word w) :=
  let x:=doubleCeil n d
  let q:=cutScan x.result M (w+2) 0
  WithGates.mk q.result (x.gates+q.gates)

theorem rate_register {w} (M : ℕ) (a d : Word w) (hm:0<M) (pa:0<val a) (pd:0<val d) :
    val (rateRegister M a d).result=dyadicCutoff M (2*⌈(val a:ℚ)/(val d:ℚ)⌉₊) ∧
      (rateRegister M a d).gates≤w*(6*(w+1))+6*w+9*(w+1)+(w+2)*(6*(w+2)) := by
  let x:=doubleCeil a d
  obtain ⟨v,c⟩:=double_ceiling a d pd
  have pos:0<⌈(val a:ℚ)/(val d:ℚ)⌉₊:=Nat.ceil_pos.mpr (div_pos (by exact_mod_cast pa) (by exact_mod_cast pd))
  have p:0<val x.result:=by rw [show val x.result=_ from v];omega
  obtain ⟨q,b⟩:=cut_scan x.result M hm p
  exact ⟨q.trans (congrArg (dyadicCutoff M) v),Nat.add_le_add c b⟩

end MatchingPTAS.Resources.Serial
