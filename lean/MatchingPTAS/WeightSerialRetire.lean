import MatchingPTAS.WeightSerialThreshold
import MatchingPTAS.ResourceSerialWide

/-! Retirement of a block is a strict comparison against the largest
weight observed so far. The circuit works at zero and at a threshold
tie, and only uses wire products of nonnegative integers. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightPrecision
variable {n b : ℕ}

def magnitudeBits (m : ℚ) := max (Nat.log 2 m.num.natAbs) (Nat.log 2 m.den)+1
def indexBits (n : ℕ) := Nat.log 2 n+1

theorem fits_fraction (m : ℚ) :
    m.num.natAbs<2^(magnitudeBits m) ∧ m.den<2^(magnitudeBits m) := by
  constructor
  · exact (Nat.lt_pow_succ_log_self (b:=2) (by decide) _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (le_max_left _ _)))
  · exact (Nat.lt_pow_succ_log_self (b:=2) (by decide) _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (le_max_right _ _)))

theorem nonnegative_ratio (m : ℚ) (pos : 0≤m) : (m.num.natAbs:ℚ)/m.den=m := by
  have z : (m.num.natAbs:ℤ)=m.num:=Int.natAbs_of_nonneg (Rat.num_nonneg.mpr pos)
  have a : (m.num.natAbs:ℚ)=(m.num:ℚ):=calc
    _=((m.num.natAbs:ℤ):ℚ):=by simp
    _=_:=congrArg (fun k:ℤ=>(k:ℚ)) z
  rw [a,Rat.num_div_den]

theorem retirement_threshold (n b : ℕ) (hb : 0<b) (m : ℚ) (k : Key b) :
    ((rules n b).enabled m k=true) ↔ m < (n:ℚ)*(b:ℚ)^(exponent k+(b:ℤ)) := by
  rw [←rational_enabled_eq]
  have positive : 0<(b:ℚ):=by exact_mod_cast hb
  simp only [rationalEnabled,decide_eq_true_eq,rationalScale,exponent,zpow_add₀ positive.ne',zpow_natCast]
  have h : (b:ℚ)^(b-1)*b=(b:ℚ)^b:=by rw [←pow_succ,show b-1+1=b from by omega]
  rw [←h];ring_nf

def retireGates (b B v j : ℕ) :=
  let d:=1+j*b
  5*j*b*d+2*(d*(10*(B+d)))+v*(10*(B+d+v))+6*(B+d+v)+1

def enabledWords {B v : ℕ} (b : ℕ) (e : ℤ) (num den : Word B) (vertices : Word v) :=
  let P:=thresholdWords b e
  let lhs:=multiply num P.result.2
  let rhs:=multiply den P.result.1
  let rhs':=multiply rhs.result vertices
  let cmp:=difference (pad lhs.result v) rhs'.result
  let strict:=gNot cmp.result.2
  (⟨strict.result,P.gates+lhs.gates+rhs.gates+rhs'.gates+cmp.gates+strict.gates⟩ : WithGates Bool)

theorem enabled_words {B v : ℕ} (b : ℕ) (hb : 0<b) (e : ℤ) (num den : Word B) (vertices : Word v) (hd:0<val den) :
    let y:=enabledWords b e num den vertices
    (y.result=true ↔ ((val num:ℚ)/val den < (val vertices:ℚ)*(b:ℚ)^e)) ∧ y.gates≤retireGates b B v e.natAbs := by
  intro y
  let P:=thresholdWords b e
  let L:=multiply num P.result.2
  let R:=multiply den P.result.1
  let T:=multiply R.result vertices
  let cmp:=difference (pad L.result v) T.result
  have pr:=threshold_words b hb e
  have lhs:=long_product num P.result.2
  have rhs:=long_product den P.result.1
  have mul:=long_product R.result vertices
  have sub:=difference_spec (pad L.result v) T.result
  have left : val L.result=val num*(powerPair b hb e).den:=lhs.1.trans (congrArg _ pr.2.1)
  have right : val T.result=val den*(powerPair b hb e).num*val vertices:=by
    rw [show val T.result=val R.result*val vertices from mul.1,show val R.result=_ from rhs.1,show val P.result.1=_ from pr.1]
  constructor
  · change (!cmp.result.2)=true ↔ _
    have eq : cmp.result.2=true ↔ val T.result≤val L.result:=by simpa [cmp] using sub.1
    rw [Bool.not_eq_true',←Bool.not_eq_true,eq,not_le,left,right,←powerPair_value b hb e]
    change _ ↔ (val num:ℚ)/val den < val vertices*((powerPair b hb e).num/(powerPair b hb e).den)
    rw [←mul_div_assoc,div_lt_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast (powerPair b hb e).positiveDen)]
    exact_mod_cast (by simp [mul_assoc,mul_left_comm,mul_comm] : val num*(powerPair b hb e).den < val den*(powerPair b hb e).num*val vertices ↔ _)
  · dsimp only [retireGates]
    change P.gates+L.gates+R.gates+T.gates+cmp.gates+1≤_
    have pg:=pr.2.2
    have lc : L.gates≤powerWidth b e.natAbs*(10*(B+powerWidth b e.natAbs)):=lhs.2
    have rc : R.gates≤powerWidth b e.natAbs*(10*(B+powerWidth b e.natAbs)):=rhs.2
    have tc : T.gates≤v*(10*(B+powerWidth b e.natAbs+v)):=mul.2
    have cc : cmp.gates=6*(B+powerWidth b e.natAbs+v):=sub.2.2
    change P.gates≤_ at pg
    conv_rhs at lc => rw [power_width]
    conv_rhs at rc => rw [power_width]
    conv_rhs at tc => rw [power_width]
    conv_rhs at cc => rw [power_width]
    omega

def serialEnabled (n b : ℕ) (m : ℚ) (k : Key b) :=
  let B:=magnitudeBits m
  enabledWords b (exponent k+b) (fromNat B m.num.natAbs) (fromNat B m.den) (fromNat (indexBits n) n)

theorem serial_enabled (n b : ℕ) (hb : 0<b) (m : ℚ) (hm : 0≤m) (k : Key b) :
    (serialEnabled n b m k).result=(rules n b).enabled m k ∧
    (serialEnabled n b m k).gates≤retireGates b (magnitudeBits m) (indexBits n) (exponent k+b).natAbs := by
  let B:=magnitudeBits m
  have num:=fromNat_val B m.num.natAbs (fits_fraction m).1
  have den:=fromNat_val B m.den (fits_fraction m).2
  have vert:=fromNat_val (indexBits n) n (Nat.lt_pow_succ_log_self (b:=2) (by decide) _)
  have h:=enabled_words b hb (exponent k+b) (fromNat B m.num.natAbs) (fromNat B m.den) (fromNat (indexBits n) n) (by rw [den];exact m.den_pos)
  refine ⟨?_,h.2⟩
  apply Bool.eq_iff_iff.mpr
  rw [retirement_threshold n b hb m k]
  exact h.1.trans (by rw [num,den,vert,nonnegative_ratio m hm])

end MatchingPTAS.WeightBlocks
