import MatchingPTAS.ResourceGeometricCopy
import MatchingPTAS.ResourceWorkBudget

/-! # A logarithmic public deadline for a polynomial number of coin operations -/
namespace MatchingPTAS.Resources

/-- A deterministic upper bound on requests under the hard caps. -/
theorem request_polynomial (N L n k cap c A P C b Λ : ℕ) (pΛ : 0<Λ) (id : n≤2^Λ)
    (edges : N≤n^2) (windows : L≤P*Λ) (buffer : cap≤A*n*Λ^C) (color : c≤b*n) :
    (N+L)*(k*cap+k)+c+L*N≤
      ((P+1)*(k*(A+1))+b+P)*(2^Λ)^(C+3) := by
  let x:=2^Λ
  have xp : 0<x := by dsimp [x];positivity
  have pos : 1≤x^C := Nat.one_le_pow _ _ xp
  have logb : Λ≤x := Nat.le_of_lt Nat.lt_two_pow_self
  have powb:=Nat.pow_le_pow_left logb C
  have hi:=edges.trans (Nat.pow_le_pow_left id 2)
  change N≤x^2 at hi
  have wl:=windows.trans (Nat.mul_le_mul_left P logb)
  have wz : L≤P*x^2 := wl.trans (Nat.mul_le_mul_left P (by simpa using (Nat.pow_le_pow_right xp (show 1≤2 by decide))))
  have ca:=buffer.trans (Nat.mul_le_mul (Nat.mul_le_mul_left A id) powb)
  have col:=color.trans (Nat.mul_le_mul_left b id)
  change cap≤A*x*x^C at ca
  change c≤b*x at col
  have r1 : N+L≤(P+1)*x^2 := by nlinarith
  have k1 : k*cap+k≤k*(A+1)*(x*x^C) := by
    have g:=Nat.mul_le_mul_left k ca
    have h:=Nat.mul_le_mul_left k (show 1≤x*x^C from Nat.mul_pos xp pos)
    nlinarith
  have r2:=Nat.mul_le_mul r1 k1
  have r3:=Nat.mul_le_mul wl hi
  have r4:=Nat.mul_le_mul_right (P*x^3) pos
  have c1 : x≤x^(C+3) := by simpa using Nat.pow_le_pow_right xp (show 1≤C+3 by omega)
  have c2:=Nat.mul_le_mul_left b c1
  change _≤_*x^(C+3)
  have nx : L*N≤P*x^(C+3) := calc
    L*N≤(P*x)*x^2 := r3
    _ = P*x^3 := by ring
    _ ≤ (P*x^3)*x^C := by simpa [Nat.mul_comm] using r4
    _ = P*x^(C+3) := by rw [pow_add];ring
  calc
    _ ≤ ((P+1)*x^2)*(k*(A+1)*(x*x^C))+b*x^(C+3)+P*x^(C+3) :=
      Nat.add_le_add (Nat.add_le_add r2 (col.trans c2)) nx
    _ = _ := by rw [pow_add];ring

/-- m+h fair-word attempts per rational Bernoulli request suffice for
a single global loss 2^{-h}, with m growing only logarithmically. -/
theorem request_logarithm (N L n k cap c A P C b Λ : ℕ) (pΛ : 0<Λ) (id : n≤2^Λ)
    (edges : N≤n^2) (windows : L≤P*Λ) (buffer : cap≤A*n*Λ^C) (color : c≤b*n) :
    let U:=(P+1)*(k*(A+1))+b+P
    (N+L)*(k*cap+k)+c+L*N≤2^((C+3+U)*Λ) := by
  intro U
  have eq:=(request_polynomial N L n k cap c A P C b Λ pΛ id edges windows buffer color)
  have mx : U≤2^U := Nat.le_of_lt Nat.lt_two_pow_self
  have lift:=Nat.mul_le_mul_right ((2^Λ)^(C+3)) mx
  have ex : U+Λ*(C+3)≤(C+3+U)*Λ := by nlinarith
  apply (eq.trans lift).trans
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) ex

end MatchingPTAS.Resources
