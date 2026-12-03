import MatchingPTAS.WeightSerialClass
import MatchingPTAS.ResourceSerialROM
import MatchingPTAS.ResourceSerialWide
import MatchingPTAS.WeightOfferPrecision

/-! The exact bounded integer sent to the machine for one surviving
weight block. Numerator scaling and denominator scaling are separate
long products, followed by one integer division and a lower clamp. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial
variable {n : ℕ}

def positiveWord {w : ℕ} (x : Word w) : WithGates (Word w) :=
  let z:=difference (zero w) x
  let select:=muxWord z.result.2 (fromNat w 1) x
  ⟨select.result,z.gates+select.gates⟩

theorem positive_word {w : ℕ} (x : Word w) (hw : 0<w) :
    val (positiveWord x).result=max 1 (val x) ∧ (positiveWord x).gates=10*w := by
  let z:=difference (zero w) x
  have a:=difference_spec (zero w) x
  have test : z.result.2=true ↔ val x=0:=by simpa [z] using a.1
  have m:=muxWord_exact z.result.2 (fromNat w 1) x
  have one:=fromNat_val w 1 (Nat.one_lt_two_pow hw.ne')
  constructor
  · change val (muxWord z.result.2 (fromNat w 1) x).result=_
    rw [m.1]
    by_cases eq:z.result.2=true
    · simp [eq,test.mp eq,one]
    · have nz:val x≠0:=fun e=>eq (test.mpr e)
      simp [eq,max_eq_right (show 1≤val x by omega)]
  · change z.gates+(muxWord _ _ _).gates=_
    rw [m.2,show z.gates=6*w from a.2.2];omega

def roundGates (b B j : ℕ) :=
  let t:=1+j*b
  let N:=b+B+t
  let D:=B+t
  5*j*b*t + B*(10*(b+B)) + t*(10*N) + t*(10*D) + N*(6*(D+1)) + 10*N

def roundWords {B : ℕ} (b : ℕ) (e : ℤ) (num den : Word B) :=
  let P:=thresholdWords b e
  let scaled:=multiply (fromNat b b) num
  let N:=multiply scaled.result P.result.2
  let D:=multiply den P.result.1
  let quot:=divide D.result N.result
  let z:=positiveWord quot.result.1
  (⟨z.result,P.gates+scaled.gates+N.gates+D.gates+quot.gates+z.gates⟩ :
    WithGates (Word (b+B+powerWidth b e.natAbs)))

theorem round_words {B : ℕ} (b : ℕ) (hb : 0<b) (e : ℤ) (num den : Word B) (pos : 0<val den) :
    let P:=powerPair b hb e
    let z:=roundWords b e num den
    val z.result=max 1 ((b*val num*P.den)/(val den*P.num)) ∧ z.gates≤roundGates b B e.natAbs := by
  intro P z
  let p:=thresholdWords b e
  let s:=multiply (fromNat b b) num
  let N:=multiply s.result p.result.2
  let D:=multiply den p.result.1
  let q:=divide D.result N.result
  have pr:=threshold_words b hb e
  have scale:=long_product (fromNat b b) num
  rw [fromNat_val b b b.lt_two_pow_self] at scale
  have nval : val N.result=b*val num*P.den:=by
    change val (multiply s.result p.result.2).result=_
    rw [(long_product ..).1,show val s.result=b*val num from scale.1,show val p.result.2=P.den from pr.2.1]
  have dval : val D.result=val den*P.num:=by
    change val (multiply den p.result.1).result=_
    rw [(long_product ..).1,show val p.result.1=P.num from pr.1]
  have dpos : 0<val D.result:=by rw [dval];apply Nat.mul_pos pos;dsimp [P,powerPair];split <;> positivity
  have qr:=divide_spec D.result dpos N.result
  have value : val q.result.1=val N.result/val D.result:=by
    rw [←qr.1,Nat.mul_comm (val (divide D.result N.result).result.1) (val D.result),Nat.mul_add_div dpos, Nat.div_eq_of_lt qr.2.1,Nat.add_zero]
  have clamp:=positive_word q.result.1 (by rw [power_width];omega)
  refine ⟨?_,?_⟩
  · exact clamp.1.trans (by rw [value,nval,dval])
  · have pg : p.gates≤5*e.natAbs*b*(1+e.natAbs*b):=pr.2.2
    have sg : s.gates≤B*(10*(b+B)):=scale.2
    have ng:= (long_product s.result p.result.2).2
    have dg:= (long_product den p.result.1).2
    change p.gates+s.gates+N.gates+D.gates+q.gates+(positiveWord q.result.1).gates≤_
    dsimp only [roundGates]
    change N.gates≤_ at ng
    change D.gates≤_ at dg
    have qg : q.gates=(b+B+powerWidth b e.natAbs)*(6*(B+powerWidth b e.natAbs+1)):=qr.2.2
    have cg : (positiveWord q.result.1).gates=10*(b+B+powerWidth b e.natAbs):=clamp.2
    conv_rhs at ng => rw [power_width]
    conv_rhs at dg => rw [power_width]
    conv_rhs at qg => rw [power_width]
    conv_rhs at cg => rw [power_width]
    omega

def serialUnits {b : ℕ} (k : Key b) (x : Record n) :=
  let B:=rowBits x
  roundWords b (exponent k) (fromNat B x.weight.num.natAbs) (fromNat B x.weight.den)

theorem serial_units {b : ℕ} (k : Key b) (x : Record n) (hb : 0<b) :
    val (serialUnits k x).result=units b k.1 k.2 x.weight ∧
      (serialUnits k x).gates≤roundGates b (rowBits x) (exponent k).natAbs := by
  let B:=rowBits x
  have a:=fromNat_val B x.weight.num.natAbs (row_fits x).1
  have d:=fromNat_val B x.weight.den (row_fits x).2
  have p:=round_words b hb (exponent k) (fromNat B x.weight.num.natAbs) (fromNat B x.weight.den) (by rw [d];exact x.weight.den_pos)
  rw [←roundRow_correct b hb k x]
  exact ⟨p.1.trans (by rw [a,d];rfl),p.2⟩

end MatchingPTAS.WeightBlocks
