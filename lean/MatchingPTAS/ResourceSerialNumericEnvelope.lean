import MatchingPTAS.ResourceSerialChildBill
import MatchingPTAS.ResourceSerialAdminSpace
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Fixed polynomials for the serial copy. The gate parameter includes
the initialized scorer's polynomial. The storage parameter is evaluated
at the logarithmic input and confidence width only. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial

structure CopyShape where
  slots : ℕ
  colors : ℕ
  capacity : ℕ
  labels : ℕ
  toll : ℕ
  stages : ℕ
  grid : ℕ
  rounding : ℕ
  rates : ℕ
  address : ℕ
  coefficient : ℕ
  windows : ℕ
  ticket : ℕ

def CopyShape.scoreArgument (s : CopyShape) {R : Type} [CommSemiring R] (x : R) : R:=
  x+s.capacity*x+x+s.labels+(s.address+x+1)+s.coefficient*(x+1)+(s.grid*x^2+2+s.rounding*x)

def CopyShape.controlArgument (s : CopyShape) {R : Type} [CommSemiring R] (x : R) : R:=
  s.scoreArgument x+s.slots+s.colors+s.toll+(s.stages*x+1)+(s.rates*x^2+1)+
  ((s.slots+1)*s.capacity*x+1)+(s.stages*x+3)+(s.windows+3)*x+s.windows*x+x^2+s.ticket*x^2

def fixedWork {R : Type} [CommSemiring R] (x : R) : R:=10000*(x+1)^7

theorem fixed_work (x : ℕ) : startupPolynomial x≤fixedWork x ∧ stepPolynomial x≤fixedWork x:=by
  unfold startupPolynomial stepPolynomial fixedWork replayCounterBound replayBill coinNodeBound
  rw [controller_polynomial];dsimp only
  constructor <;> ring_nf <;> omega

theorem polys_mono (P : Polynomial ℕ) {x y : ℕ} (h : x≤y) : P.eval x≤P.eval y:=by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum]
  exact Finset.sum_le_sum (fun i _=>Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

def CopyShape.computation (s : CopyShape) (P : Polynomial ℕ) : Polynomial ℕ :=
  let z:=s.controlArgument Polynomial.X
  fixedWork (z+P.comp z)

theorem CopyShape.computation_value (s : CopyShape) (P : Polynomial ℕ) (x : ℕ) :
    (s.computation P).eval x=fixedWork (s.controlArgument x+P.eval (s.controlArgument x)):=by
  simp [computation,fixedWork,controlArgument,scoreArgument,Polynomial.eval_comp]

def CopyShape.limbs (s : CopyShape) :=s.grid+s.rounding+s.stages+s.rates+9

def CopyShape.panelPolynomial (s : CopyShape) {R : Type} [CommSemiring R] (x : R) : R :=
  let k:R:=s.slots
  let b:R:=s.colors
  let c:R:=s.capacity
  let l:R:=s.labels
  let d:R:=s.limbs
  let st:R:=s.stages
  let u:=d*x
  let w:=d*x^2
  let frame:=(b+k)*(x+1)+k*(3*w+2*u+x+5)+k*(6+u)+2*k*(2*x+2*l+1)*c
  let temp:=((1+(x+x+(l+l)))*(k*c))*6+16*(x+2*w+u+6)+k*(x+u+4)
  let rate:=16*(st*x+1)^3*w+(3*(st*x+1)+2)*w+2*w+3*(st*x+1)
  2*frame+temp+k*rate

theorem CopyShape.panel_value (s : CopyShape) (x : ℕ) :
    s.panelPolynomial x=physicalHeadroom x s.slots s.capacity s.colors s.labels s.stages s.limbs:=by
  simp [panelPolynomial,physicalHeadroom,frame_shape_formula,transientPanel]

def CopyShape.storagePolynomial (s : CopyShape) {R : Type} [CommSemiring R] (x : R) : R :=
  let q:=(s.windows+3)*x
  (2*q+1)*(1+s.windows*x)+1+s.panelPolynomial x

theorem CopyShape.storage_value (s : CopyShape) (x : ℕ) :
    (s.storagePolynomial (Polynomial.X : Polynomial ℕ)).eval x=s.storagePolynomial x:=by
  simp [storagePolynomial,panelPolynomial]

theorem CopyShape.bounded_wordBits (d : ℕ) : wordBits d≤d:=by
  unfold wordBits
  split
  · omega
  · have:=Nat.log_le_self 2 (d-1);omega

end MatchingPTAS.Resources.Serial
