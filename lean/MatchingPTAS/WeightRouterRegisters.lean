import MatchingPTAS.WeightSerialPowers
import MatchingPTAS.ResourceSerialWide

/-! Register schedules for the two repeated arithmetic kernels. The input
bit order and the program counter are public; the only data carried from
one digit to the next are the displayed accumulator and remainder. -/
namespace MatchingPTAS.WeightBlocks
open Resources.Serial

structure DivisionRow (w : ℕ) where
  width : ℕ
  quotient : Word width
  remainder : Word w

def highBits : {l : ℕ}→Word l→List Bool
  | _,.nil=>[]
  | _,.bit b bs=>highBits bs++[b]

theorem high_length {l : ℕ} (x : Word l) : (highBits x).length=l := by
  induction x with | nil=>rfl | bit b bs ih=>simp [highBits,ih]

def divisionDigit {w : ℕ} (d : Word w) (x : Bool) (s : DivisionRow w) : WithGates (DivisionRow w) :=
  let raised:=Word.bit x s.remainder
  let sub:=difference raised (widen d)
  let choose:=if sub.result.2 then sub.result.1 else raised
  ⟨⟨s.width+1,Word.bit sub.result.2 s.quotient,(splitTop choose).1⟩,sub.gates⟩

def runDivide {w : ℕ} (d : Word w) (bits : List Bool) (s : DivisionRow w) (spent : ℕ) :=
  bits.foldl (fun state b=>
    let next:=divisionDigit d b state.result
    (⟨next.result,state.gates+next.gates⟩ : WithGates (DivisionRow w))) ⟨s,spent⟩

theorem division_registers {w l : ℕ} (d : Word w) (x : Word l) :
    runDivide d (highBits x) ⟨0,.nil,zero w⟩ 0=
      ⟨⟨l,(divide d x).result.1,(divide d x).result.2⟩,(divide d x).gates⟩ := by
  induction x with
  | nil=>rfl
  | bit b bs ih=>
    change (highBits bs++[b]).foldl _ _=_
    rw [List.foldl_append,show (highBits bs).foldl _ _=_ from ih]
    rfl

theorem division_row_width {w : ℕ} (d : Word w) (xs : List Bool) (s : DivisionRow w) (spent : ℕ) :
    (runDivide d xs s spent).result.width=s.width+xs.length := by
  induction xs generalizing s spent with
  | nil=>simp [runDivide]
  | cons x xs ih=>
    change (runDivide d xs (divisionDigit d x s).result (spent+(divisionDigit d x s).gates)).result.width=_
    rw [ih];change (s.width+1)+xs.length=s.width+(xs.length+1);omega

/-- Maximum width over the quotient register, the two live remainders,
the extended denominator and both possible results of the subtract-and-
select step. This counts both inputs as well. -/
theorem division_storage {w l : ℕ} (d : Word w) (x : Word l) (xs ys : List Bool) (partition : highBits x=xs++ys) :
    let stage:=runDivide d xs ⟨0,.nil,zero w⟩ 0
    l+w+stage.result.width+2*w+4*(w+1)+1 ≤ 2*l+7*w+5 := by
  intro stage
  have length:xs.length+ys.length=l:=by simpa [partition] using high_length x
  have eq:stage.result.width=xs.length:=by simpa [stage] using division_row_width d xs (⟨0,.nil,zero w⟩ : DivisionRow w) 0
  omega

structure PowerRow where
  width : ℕ
  word : Word width

def nextPower {b : ℕ} (base : Word b) (s : PowerRow) : WithGates PowerRow :=
  let product:=multiply s.word base
  ⟨⟨s.width+b,product.result⟩,product.gates⟩

def powerLoop {b : ℕ} (base : Word b) (steps : ℕ) (s : PowerRow) (spent : ℕ) : WithGates PowerRow :=
  match steps with
  | 0=>⟨s,spent⟩
  | k+1=>let r:=nextPower base s;powerLoop base k r.result (spent+r.gates)

theorem power_loop {b : ℕ} (base : Word b) (steps : ℕ) (s : PowerRow) (spent : ℕ) :
    let q:=powerLoop base steps s spent
    val q.result.word=val s.word*val base^steps ∧ q.result.width=s.width+steps*b ∧
    q.gates≤spent+steps*(b*(10*(s.width+steps*b))) := by
  induction steps generalizing s spent with
  | zero=>simp [powerLoop]
  | succ k ih=>
    let r:=nextPower base s
    obtain ⟨out,w,cost⟩:=ih r.result (spent+r.gates)
    have d:val r.result.word=val s.word*val base:=(long_product s.word base).1
    have e:r.result.width=s.width+b:=rfl
    have used:r.gates≤b*(10*(s.width+b)):=(long_product s.word base).2
    rw [d] at out;rw [e] at w cost
    refine ⟨out.trans (by rw [pow_succ];ring),w.trans (by ring),cost.trans ?_⟩
    have one : b≤(k+1)*b:=by simpa using (Nat.mul_le_mul_right b (show 1≤k+1 by omega))
    have small : b*(10*(s.width+b))≤b*(10*(s.width+(k+1)*b)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left one _))
    rw [show s.width+b+k*b=s.width+(k+1)*b from by ring,Nat.succ_mul (n:=k) (m:=b*(10*(s.width+(k+1)*b)))]
    omega

theorem power_registers (b j : ℕ) (e : Fin (j+1)) :
    let initial:PowerRow:=⟨1,.bit true .nil⟩
    let p:=powerLoop (fromNat b b) e initial 0
    val p.result.word=b^e.val ∧
      b+p.result.width+4*(p.result.width+b)+3≤5*(1+j*b)+5*b+3 ∧
      p.gates≤j*(b*(10*(1+j*b))) := by
  intro initial p
  have f:=power_loop (fromNat b b) e.val initial 0
  have bound:e.val≤j:=by omega
  have w:p.result.width=1+e.val*b:=f.2.1
  refine ⟨?_,?_,?_⟩
  · simpa [initial,val,bit,fromNat_val b b b.lt_two_pow_self] using f.1
  · have le:=Nat.mul_le_mul_right b bound
    rw [w];omega
  · apply f.2.2.trans;change 0+e.val*(b*(10*(1+e.val*b)))≤_
    rw [Nat.zero_add];gcongr

end MatchingPTAS.WeightBlocks
