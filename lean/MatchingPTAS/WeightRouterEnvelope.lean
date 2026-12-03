import MatchingPTAS.WeightRouterScan

/-! A single ordinary polynomial upper envelope for the exact gate
formula. No hidden dependence on the unknown range of input weights. -/
namespace MatchingPTAS.WeightBlocks
variable {b B v L : ℕ}

def routingPolynomial (s : ℕ) :=
  updateGates s s s (s*(s+s+1)) (s+2*s+2) (s+s) +
    (s*(s+s+1))*((s*(s+s+1)+s)*(3*s+3*(s+2*s+2)+5))

theorem routing_envelope (h₁:b≤L) (h₂:B+1≤L) (h₃:v≤L) (d : ℕ) (h₄:d≤L) :
    let T:=b*(b+d+1)
    let w:=B+2*b+2
    updateGates b (B+1) v T w (B+b)+T*((T+b)*(3*b+3*w+5))≤routingPolynomial L := by
  intro T w
  have h₅:B≤L:=by omega
  have cnt:T≤L*(L+L+1):=by dsimp [T];gcongr
  have aw:w≤L+2*L+2:=by dsimp [w];gcongr
  have exp:B+b≤L+L:=Nat.add_le_add h₅ h₁
  unfold routingPolynomial updateGates maximumGates classGates offsetGates offsetWidth retireGates roundGates
  dsimp only
  gcongr

theorem routing_polynomial_degree (L : ℕ) : routingPolynomial L≤40000*(L+1)^6 := by
  simp only [routingPolynomial,updateGates,maximumGates,classGates,roundGates,retireGates,offsetGates,offsetWidth]
  nlinarith only [Nat.zero_le (L^6),Nat.zero_le (L^5),Nat.zero_le (L^4),Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]

end MatchingPTAS.WeightBlocks
