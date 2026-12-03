import MatchingPTAS.WeightRoutedStorage
import MatchingPTAS.PrefixGridArithmetic

/-! The two parallel reductions increase the logarithmic space exponent by
at most two. Constants below depend only on the fixed approximation settings. -/
namespace MatchingPTAS.WeightBlocks
open Resources UnknownLength

private theorem at_least (x : ℕ) {y : ℕ} (positive : 1≤y) : x≤x*y := by
  simpa using Nat.mul_le_mul_left x positive

set_option maxHeartbeats 750000 in
theorem wrapper_space (b W A C D : ℕ) :
    ∃ K, ∀ n Λ B v q d cap w : ℕ, 0<n → 0<Λ → 1<b → Nat.log 2 n+1≤Λ →
      v≤Λ → q≤D*Λ → d≤D*Λ → cap≤A*n*Λ^C → w≤A*n*Λ^C*(W+Λ) →
      let inner := (q+(1+((v+v)+(W+W)+1)*cap))+w*d
      (1+((B+1)+(B+1)))+(((b+(B+B+b))+inner)+1)*(b*(b+Nat.log b n+1)) ≤
        K*n*Λ^(C+2)*(B+Λ) := by
  let R := 2*W+3
  let P := D+1+R*A + A*(W+1)*D
  let K := 5+(2*b+2+P+1)*(b*(b+1))
  refine ⟨K,?_⟩
  intro n Λ B v q d cap w hn hΛ hb logn ids clk runs caplim wlim inner
  let X := n*Λ^C*(B+Λ)
  let Y := X*Λ
  let Z := Y*Λ
  have scale : 0<n*Λ^C := by positivity
  have small : B+Λ≤X := by dsimp [X];rw [mul_comm];exact at_least _ scale
  have LX : Λ≤X := by omega
  have BX : B≤X := by omega
  have XY : X≤Y := at_least _ hΛ
  have YZ : Y≤Z := at_least _ hΛ
  have unit : 1≤X := by omega
  have ry : Λ≤Y := LX.trans XY
  have record : (v+v)+(W+W)+1 ≤ R*Λ := by
    have coeff := at_least (2*W+1) hΛ
    dsimp [R];nlinarith
  have buffer : ((v+v)+(W+W)+1)*cap ≤ (R*A)*X := by
    calc
      _ ≤ (R*Λ)*(A*n*Λ^C) := Nat.mul_le_mul record caplim
      _ ≤ (R*(A*n*Λ^C))*(B+Λ) := by rw [show R*Λ*(A*n*Λ^C)=R*(A*n*Λ^C)*Λ by ring];gcongr;omega
      _ = _ := by dsimp [X];ring
  have sizeW : W+Λ≤(W+1)*(B+Λ) := by
    have enough := at_least W (show 1≤B+Λ by omega)
    nlinarith
  have copy : w≤(A*(W+1))*X := wlim.trans <| calc
    _ ≤ (A*n*Λ^C)*((W+1)*(B+Λ)) := Nat.mul_le_mul_left _ sizeW
    _ = _ := by dsimp [X];ring
  have subgroup : w*d ≤ (A*(W+1)*D)*Y := (Nat.mul_le_mul copy runs).trans_eq (by dsimp [Y];ring)
  have header : q ≤ D*Y := clk.trans (Nat.mul_le_mul_left _ ry)
  have bufY := buffer.trans (Nat.mul_le_mul_left (R*A) XY)
  have oneY : 1≤Y := by omega
  have innerY : inner≤P*Y := by dsimp [inner,P];nlinarith only [header,bufY,subgroup,oneY]
  have logb : Nat.log b n+1≤Λ := (Nat.succ_le_succ (Nat.log_anti_left (b:=b) (c:=2) (n:=n) (by decide) (by omega))).trans logn
  have count : b*(b+Nat.log b n+1)≤(b*(b+1))*Λ := by
    have grow := at_least b hΛ
    calc
      _ ≤ b*((b+1)*Λ) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = _ := by ring
  have key : b+(B+B+b) ≤ (2*b+2)*Y := by
    have big : 1≤Y := by omega
    have grow := at_least (2*b) big
    nlinarith only [grow,BX,XY]
  have row : (b+(B+B+b))+inner+1≤(2*b+2+P+1)*Y := by nlinarith only [key,innerY,oneY]
  have bank := Nat.mul_le_mul row count
  have headerZ : 1+((B+1)+(B+1))≤5*Z := by omega
  have expand : K*n*Λ^(C+2)*(B+Λ)=5*Z + (2*b+2+P+1)*(b*(b+1))*Z := by
    dsimp [K,Z,Y,X];rw [pow_add];ring
  rw [expand]
  apply Nat.add_le_add headerZ
  exact bank.trans_eq (by dsimp [Z];ring)

end MatchingPTAS.WeightBlocks
