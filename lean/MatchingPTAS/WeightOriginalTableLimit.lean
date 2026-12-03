import MatchingPTAS.WeightPublicBankSpace
import MatchingPTAS.CausalAllWeightsSpace
import MatchingPTAS.CausalProgramFaults

/-! Uniform limit on the number of distinct original weights in all
live archives and prefix buffers. This count is independent of their
numerator and denominator lengths. -/
namespace MatchingPTAS.CausalCall
open WeightBlocks Resources UnknownLength

theorem original_table_limit {b : ℕ} {τ : ℚ} (hb : 1<b) (t : TuningInput (b^b) τ) (I : ℕ) :
    ∃Z e : ℕ,∀n h,0<n →
      let Λ:=logBudget n h
      let a:=t.program I n scoreDen
      let T:=publicThreshold t I n (h+1) b (t.errorCount I)
      let cap:=2*n*(b^b*b*level b n h)
      let j:=bankSize n (1+(1/(b:ℝ))/((b^b:ℕ):ℝ))
      let rows:=b*(b+Nat.log b n+1)*(cap+j*max (2*n*T) (2*a.K*t.capacity I n))
      rows≤Z*n*Λ^e := by
  let k:=(t.program I 0 scoreDen).K
  let e:=(t.rankGate I).exponent
  let c:=t.capacityFactor I+1
  obtain ⟨D,params⟩:=public_parameters b hb
  obtain ⟨A,small⟩:=threshold_size t I b (t.errorCount I)
  let F:=2*(A*2^e+k*c)
  let coeff:=b*(b+1)*(D+D*F)
  refine ⟨coeff,e+2,?_⟩
  intro n h hn Λ a T cap j rows
  obtain ⟨pos,_,_,_,jb,capb⟩:=params n h hn
  have next : logBudget n (h+1)≤2*Λ:=by dsimp [Λ,logBudget];omega
  have rank : T≤A*2^e*Λ^e:=by
    apply (small n (h+1)).trans
    simpa [e,mul_pow,Nat.mul_assoc] using Nat.mul_le_mul_left A (Nat.pow_le_pow_left next e)
  have plus : t.capacity I n≤c*n:=t.capacity_linear I n hn
  have posE : 1≤Λ^e:=Nat.one_le_pow _ _ pos
  have p : 2*n*T≤F*n*Λ^e:=by
    have r:=Nat.mul_le_mul_left (2*n) rank
    dsimp only [F];nlinarith only [r,Nat.zero_le (k*c*n*Λ^e)]
  have q : 2*a.K*t.capacity I n≤F*n*Λ^e:=by
    change 2*k*t.capacity I n≤_
    have c1:=Nat.mul_le_mul_left (2*k) plus
    have c2:=Nat.mul_le_mul_left (2*k*c*n) posE
    dsimp only [F];nlinarith only [c1,c2,Nat.zero_le (A*2^e*n*Λ^e)]
  have per:=Nat.mul_le_mul jb (max_le p q)
  have lv : Nat.log b n+1≤Λ:=by
    have sub:=Nat.log_anti_left (n:=n) (by decide : 1<2) hb
    dsimp [Λ,logBudget];omega
  have keys : b*(b+Nat.log b n+1)≤b*(b+1)*Λ:=by
    apply le_trans _ (show b*((b+1)*Λ)=b*(b+1)*Λ by ring).le
    apply Nat.mul_le_mul_left
    have z:=Nat.mul_le_mul_left b pos
    nlinarith only [lv,z]
  have grow:=Nat.mul_le_mul_left (D*n*Λ) posE
  change j*max (2*n*T) (2*a.K*t.capacity I n)≤D*Λ*(F*n*Λ^e) at per
  have branch : cap+j*max (2*n*T) (2*a.K*t.capacity I n)≤(D+D*F)*n*Λ*Λ^e:=by
    change cap≤D*n*Λ at capb
    nlinarith only [capb,grow,per]
  apply (Nat.mul_le_mul keys branch).trans_eq
  dsimp only [coeff];rw [pow_add];ring

end MatchingPTAS.CausalCall
