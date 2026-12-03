import MatchingPTAS.WeightRouterRegisters
import MatchingPTAS.WeightRouterLimits
import MatchingPTAS.WeightSerialKey
import MatchingPTAS.WeightSerialRetire

/-! One width covers all arithmetic registers on a reachable outer update.
It depends linearly on input precision for each fixed approximation parameter
and only logarithmically on the number of vertices. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightSparseBank Finset
variable {n b : ℕ}

def arithmeticWidth (b B v : ℕ) :=
  4+b+(B+1)+powerWidth b (B+b)+v+offsetWidth b (B+1)

theorem register_bound (B b v : ℕ) :
    arithmeticWidth b B v≤16*(b+1)^2*(B+v+1) := by
  simp only [arithmeticWidth,power_width,offsetWidth]
  nlinarith only [Nat.zero_le (b^2*B),Nat.zero_le (b^2*v),Nat.zero_le (b^2),Nat.zero_le (b*B),Nat.zero_le (b*v),
    Nat.zero_le b,Nat.zero_le v,Nat.zero_le B]

theorem reachable_width (hb : 1<b) (B : ℕ) (q : List (Record n)) (fit : ∀y∈q,recordBound B y)
    (x : Record n) (fitX:recordBound B x) (k : Key b) (eligible:k∈(shape (rules n b) q).keys∪hits b x) :
    let V:=indexBits n
    let U:=arithmeticWidth b B V
    let a:=rowBits x
    let s:=powerWidth b (exponent k).natAbs
    let t:=powerWidth b (exponent k+b).natAbs
    (b+a+s≤U ∧ a+s≤U ∧ B+1+t+V≤U ∧ offsetWidth b a≤U ∧ 2*a+1≤U) ∧
    2*(b+a+s)+7*(a+s)+5≤9*U+5 ∧
      5*(1+(exponent k).natAbs*b)+5*b+3≤10*U+3 := by
  intro V U a s t
  have width:=row_bits_le B x fitX
  have range:=update_exponents hb q fit x fitX k eligible
  have e:=Nat.mul_le_mul_right b range.1
  have f:=Nat.mul_le_mul_right b range.2.1
  have offset : offsetWidth b a≤offsetWidth b (B+1):=by unfold offsetWidth;gcongr <;> omega
  have sa : s≤powerWidth b (B+b):=by rw [show s=1+(exponent k).natAbs*b from power_width ..,power_width];omega
  have ta : t≤powerWidth b (B+b):=by rw [show t=1+(exponent k+b).natAbs*b from power_width ..,power_width];omega
  have aB : a≤B:=width
  have count : 2*a+1≤offsetWidth b a:=by dsimp [offsetWidth];omega
  have total : U=4+b+(B+1)+powerWidth b (B+b)+V+offsetWidth b (B+1):=rfl
  have est : 1+(exponent k).natAbs*b≤powerWidth b (B+b):=by rw [power_width];omega
  omega

end MatchingPTAS.WeightBlocks
