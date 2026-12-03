import MatchingPTAS.WeightHorizonSelect
import MatchingPTAS.WeightHorizonTable
import MatchingPTAS.WeightHorizonDispatch
import MatchingPTAS.WeightPublicParameters

/-! The unknown-length bank uses the integer grid at its normal input
transition. Its control cost is quadratic in the public logarithmic bound,
uniformly over the length and current contents of the stream. -/
namespace MatchingPTAS.UnknownLength
open Resources Resources.Serial WeightBlocks LengthGrid

private theorem pow_factor {D n Λ : ℕ} (hn : n≤2^Λ) :
    D*n*Λ<2^(D+Λ+Λ+1) := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul D.lt_two_pow_self.le hn) Λ.lt_two_pow_self.le
  have e : 2^D*2^Λ*2^Λ = 2^(D+Λ+Λ) := by simp only [pow_add]
  rw [e] at h
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem operational_bank_step {b : ℕ} (hb : 1<b) :
    ∃C : ℕ,∀n h : ℕ,0<n→
      let Λ:=logBudget n h
      let d:=b*(b^b)
      let f:=1+(1/(b:ℝ))/((b^b:ℕ):ℝ)
      let j:=bankSize n f
      let cap:=2*n*((b^b)*b*level b n h)
      ∃w : ℕ,w≤C*Λ ∧
        ∀(A : Fin j→OnePass n) (s : BankState A) (e : Record n),s.count<n*n→
        let denom:=fromNat (d+1) d
        let N:=fun i : Fin j=>lengthAt f i.val
        let table:=fun i : Fin j=>(computeHorizon w denom i.val).result
        let count:=fromNat w s.count
        let lim:=fromNat w cap
        controlledStep A lim table count s e=bankStep A N cap s e ∧
          (bankControl count lim table).gates≤C*Λ^2 := by
  obtain ⟨D,params⟩:=public_parameters b hb
  let U:=2*D+8
  refine ⟨5*U+(D+1)*(6*U+1)+U,?_⟩
  intro n h hn Λ d f j cap
  obtain ⟨lp,hnw,ns,_,js,capBound⟩:=params n h hn
  let w := D*Λ+D+3*Λ+3
  have Lpos : 1≤Λ := lp
  have wbound : w≤U*Λ := by
    have aux:=Nat.mul_le_mul_left D Lpos
    dsimp [w,U];nlinarith only [aux,Lpos]
  have Jbound : j≤D*Λ := js
  have cs : cap<2^w := capBound.trans_lt ((pow_factor (D:=D) hnw).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [w];omega)))
  have nfit : n*n<2^w := ns.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w];omega))
  have dpos : 0<d:=Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have den := fromNat_val (d+1) d (d.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have ds : 1+1/(d:ℝ)=f := by dsimp [d,f];push_cast;ring
  refine ⟨w,wbound.trans (Nat.mul_le_mul_right _ (by dsimp [U];omega)),?_⟩
  intro A s e length denom N table count lim
  have count_ok : val count = s.count := fromNat_val _ _ (length.trans nfit)
  have lim_ok : val lim = cap := fromNat_val _ _ cs
  have room : val count+1<2^w := by rw [count_ok];omega
  have physical (i : Fin j) : val (table i)=N i := by
    have fits : i.val<w:=by have h:=i.isLt;dsimp [w];omega
    obtain ⟨v,_⟩:=compute_horizon w denom (by simpa [denom,den] using dpos) i.val fits
    simpa only [table,N,denom,den,ds] using v
  refine ⟨controlled_step A N cap lim table count s e room count_ok lim_ok physical,?_⟩
  rw [(bank_control count lim table room).2.2.2]
  have j' : j+1≤(D+1)*Λ := by nlinarith only [Jbound,Lpos]
  have w' : 6*w+1≤(6*U+1)*Λ := by nlinarith only [wbound,Lpos]
  have m:=Nat.mul_le_mul j' w'
  have sq : Λ≤Λ^2 := by rw [pow_two];simpa using Nat.mul_le_mul_left Λ Lpos
  have cost:=Nat.mul_le_mul_left (5*U) sq
  nlinarith only [m,cost,wbound,Nat.zero_le (U*Λ^2)]

end MatchingPTAS.UnknownLength
