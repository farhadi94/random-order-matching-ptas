import MatchingPTAS.WeightSerialClass
import MatchingPTAS.ResourceSerialGCD

/-! Encode signed block numbers by shifting the dividend by a known
multiple of b. One unsigned division then gives both the key and the
decision to skip the boundary class. The offset works on negative
weight classes as well as positive ones. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial
variable {n b : ℕ}

abbrev offsetWidth (b B : ℕ) := 2*B+1+(b*(B+b)+1)

def offsetWords (b B : ℕ) (i : Fin b) (count : Word (2*B+1)) :=
  let w:=offsetWidth b B
  let bias:=fromNat w (b*(B+b)-B-i.val)
  let shifted:=plus (pad count (b*(B+b)+1)) bias false
  let qr:=divide (fromNat b b) shifted.result.1
  let eq:=difference (zero b) qr.result.2
  let keep:=gNot eq.result.2
  (⟨(keep.result,qr.result.1),shifted.gates+qr.gates+eq.gates+keep.gates⟩ :
    WithGates (Bool × Word w))

def offsetGates (b B : ℕ) :=
  let w:=offsetWidth b B
  5*w + w*(6*(b+1)) + 6*b + 1

theorem offset_words (b B : ℕ) (hb : 1<b) (i : Fin b) (count : Word (2*B+1)) (hc:val count≤2*B) :
    let c:ℤ:=(val count:ℤ)-B
    let out:=offsetWords b B i count
    (out.result.1=true ↔ (c-i)%b≠0) ∧
    (val out.result.2:ℤ)-(B+b:ℕ)=WeightClasses.block b i c ∧ out.gates=offsetGates b B := by
  intro c out
  let w:=offsetWidth b B
  let C:=b*(B+b)-B-i.val
  let h:=plus (pad count (b*(B+b)+1)) (fromNat w C) false
  let qr:=divide (fromNat b b) h.result.1
  let eq:=difference (zero b) qr.result.2
  have size : val count+C<2^w:=by
    apply Nat.lt_of_le_of_lt _ w.lt_two_pow_self
    dsimp [C,w,offsetWidth];omega
  have bias : C<2^w:=by omega
  have add:=plus_value (pad count (b*(B+b)+1)) (fromNat w C) false
  change val h.result.1+2^w*bit h.result.2=_ at add
  have equality : val h.result.1+2^w*bit h.result.2=val count+C:=calc
    _=val count+val (fromNat w C):=by simpa only [pad_val,bit,Bool.false_eq_true,ite_false,Nat.add_zero] using add
    _=_:=congrArg (val count+·) (fromNat_val w C bias)
  have av : val h.result.1=val count+C:=by
    cases v:h.result.2 <;> simp [v,bit] at equality <;> omega
  have bv:=fromNat_val b b b.lt_two_pow_self
  have pos : 0<val (fromNat b b):=by rw [bv];omega
  have d:=divide_spec (fromNat b b) pos h.result.1
  have rem : val qr.result.2=(val count+C)%b:=by
    exact (division_remainder _ _ pos).trans (congrArg₂ Nat.mod av bv)
  have quot : val qr.result.1=(val count+C)/b:=by
    have haveD : val qr.result.1*b+val qr.result.2=val count+C:=by simpa only [bv,av] using d.1
    rw [←haveD,Nat.mul_comm (val qr.result.1) b,Nat.mul_add_div (by omega : 0<b),Nat.div_eq_of_lt (by simpa only [bv] using d.2.1)];simp only [Nat.add_zero]
  have mult : B+b≤b*(B+b):=by simpa using Nat.mul_le_mul_right (B+b) (show 1≤b by omega)
  have shift : ((val count+C:ℕ):ℤ)=(c-i)+(B+b:ℕ)*(b:ℤ):=by
    dsimp [C,c];rw [Nat.cast_sub (by have:=i.isLt;omega),Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_add];push_cast;ring
  have ib : (b:ℤ)≠0:=by exact_mod_cast (by omega : b≠0)
  have modSame : (((val count+C)%b:ℕ):ℤ)=(c-i)%b:=by
    rw [Int.natCast_emod,shift,Int.add_mul_emod_self_right]
  have modZero : val qr.result.2=0 ↔ (c-i)%b=0:=by rw [rem,←modSame];exact_mod_cast Iff.rfl
  have test : eq.result.2=true ↔ val qr.result.2=0:=by simpa [eq] using (difference_spec (zero b) qr.result.2).1
  refine ⟨?_,?_,?_⟩
  · change (!eq.result.2)=true ↔ _
    cases vv:eq.result.2 <;> simp_all
  · change (val qr.result.1:ℤ)-_=_
    rw [quot,Int.natCast_ediv,shift,Int.add_mul_ediv_right _ _ ib]
    simp [WeightClasses.block]
  · change h.gates+qr.gates+eq.gates+1=_
    rw [show h.gates=5*w from plus_gates ..,show qr.gates=w*(6*(b+1)) from d.2.2,
      show eq.gates=6*b from (difference_spec ..).2.2];rfl

def classCount (b : ℕ) (x : Record n) :=
  let B:=rowBits x
  countThresholds (2*B+1) (serialThreshold b x) (2*B)

theorem class_count_value (b : ℕ) (x : Record n) (hb:1<b) :
    ((val (classCount b x).result:ℤ)-rowBits x)=Int.log b x.weight ∧ val (classCount b x).result≤2*rowBits x:=by
  have first:=(serial_class hb x).1
  have second:=(class_precision x (rowBits x) b (row_fits x) hb).2
  change (val (classCount b x).result:ℤ)-rowBits x=Int.log b x.weight at first
  exact ⟨first,by omega⟩

def offsetKey (b B : ℕ) (i : Fin b) (count : Word (2*B+1)) :=
  let y:=offsetWords b B i count
  (⟨(if y.result.1 then some (i,(val y.result.2:ℤ)-(B+b:ℕ)) else none),y.gates⟩ : WithGates (Option (Key b)))

theorem offset_key (b : ℕ) (x : Record n) (hb:1<b) (i : Fin b) :
    let c:=Int.log b x.weight
    let result:=offsetKey b (rowBits x) i (classCount b x).result
    result.result=(if (c-i)%b≠0 then some (i,WeightClasses.block b i c) else none) ∧ result.gates=offsetGates b (rowBits x) := by
  intro c result
  have cc:=class_count_value b x hb
  have off:=offset_words b (rowBits x) hb i _ cc.2
  simp only [cc.1] at off
  dsimp only [result,offsetKey]
  rw [off.2.1]
  refine ⟨?_,off.2.2⟩
  by_cases kept:(c-i)%b≠0
  · rw [if_pos (off.1.mpr kept),if_pos kept]
  · rw [if_neg (fun h=>kept (off.1.mp h)),if_neg kept]

end MatchingPTAS.WeightBlocks
