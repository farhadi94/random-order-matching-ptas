import MatchingPTAS.ResourceSerialControllerBill
import MatchingPTAS.ResourceSerialRegisterTrace

/-! Explicit polynomial for the per-copy startup and transition bills,
including the independent replay counter and the bounded-retry fair words. -/
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap w v : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}
def replayCounterBound (X : ℕ) := replayBill X X X X X+X*X*(5*X)

theorem RegisterMachine.component_bills (m : RegisterMachine a n cap w v) (H X : ℕ)
    (param : n≤X ∧ a.K≤X ∧ cap≤X ∧ v≤X ∧ m.B≤X ∧ m.C≤X ∧ w≤X ∧ m.S+1≤X ∧ m.rateWidth+1≤X ∧
      m.countWidth≤X ∧ m.clockWidth≤X ∧ H≤X) :
    m.arrivalBill≤controllerPoly X ∧ m.boundaryBill H≤controllerPoly X ∧ m.cursorBill≤replayCounterBound X:=by
  have totals:=combined_controller_bill _ _ _ _ _ _ _ _ _ _ _ _ X param
  obtain ⟨hn,hk,hcap,hv,hB,hC,hw,hS,ho,hq,hu,hs⟩:=param
  refine ⟨?_,?_,?_⟩
  · unfold arrivalBill;omega
  · unfold boundaryBill;omega
  · dsimp only [cursorBill,replayCounterBound,replayBill];gcongr

def coinNodeBound (X : ℕ) := (X+1)*(2*(6*(X+1)+1))

def startupPolynomial (X : ℕ) :=
  X*(X*(5*X)+6*X)+X*(6*X)+22*X+X*(controllerPoly X+replayCounterBound X)+
     (X*(X*X+X)+X*X+X*X)*coinNodeBound X

def stepPolynomial (X : ℕ) :=
  (1+X)*(6*X)+controllerPoly X+X*(controllerPoly X+replayCounterBound X)+
    (1+X)*(X*X+X)*coinNodeBound X

theorem computed_child_bills (n k cap N b j q t h X arrival boundary cursor : ℕ)
    (bounds : n≤X ∧ k≤X ∧ cap≤X ∧ N≤X ∧ b≤X ∧ j≤X ∧ q≤X ∧ t≤X ∧ h≤X)
    (bill : arrival≤controllerPoly X ∧ boundary≤controllerPoly X ∧ cursor≤replayCounterBound X) :
    (j*(N*(5*q)+6*q)+j*(6*q)+22*k+j*(boundary+cursor)+(j*(k*cap+k)+b*n+j*N)*((t+1)*(2*(6*(h+1)+1))) ≤ startupPolynomial X) ∧
    ((1+j)*(6*q)+arrival+j*(boundary+cursor)+(1+j)*(k*cap+k)*((t+1)*(2*(6*(h+1)+1)))≤stepPolynomial X):=by
  obtain ⟨hn,hk,hcap,hN,hb,hj,hq,ht,hw⟩:=bounds
  obtain ⟨a,u,v⟩:=bill
  constructor <;> dsimp only [startupPolynomial,stepPolynomial,coinNodeBound] <;> gcongr

end MatchingPTAS.Resources.Serial
