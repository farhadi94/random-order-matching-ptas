import MatchingPTAS.ResourceSerialStageCount
import MatchingPTAS.CausalGeometryConstants

namespace MatchingPTAS.Resources.Serial

/-- Uniform compilation of the public stage-count function. Its only
variable input is n. The three literals below depend on the chosen
design and approximation parameters. -/
theorem compiled_stages (g : Acquisition.Design) (H : ℕ) :
    ∃C : ℕ,∃p : PositiveRatio,∀ n Λ : ℕ, (0 < n) → (0 < Λ) → (n ≤ 2 ^ Λ) → (g.stages n ≤ H * Λ) →
    let w:=C*Λ
    let run:=stageCount (fromNat w n) (fromNat w p.top) (fromNat w p.bot) (fromNat w g.k)
    val run.result=g.stages n ∧ run.gates≤
      w*(10*(w+w))+(w*(6*(w+1))+6*w+9*(w+1))+(w+1)*(6*(w+1))+5*(w+1)+(w+1)*(10*((w+1)+(w+1))) := by
  let v:=max 1 (2*g.A/(g.ratio-1))
  have pos:0<v:=lt_of_lt_of_le (by norm_num : (0:ℚ)<1) (le_max_left ..)
  let p:=PositiveRatio.fromRat v pos
  let C:=p.top+p.bot+g.k+H+3
  refine ⟨C,p,?_⟩
  intro n Λ pn hΛ width stages w run
  have lt (a : ℕ) (ab:a<C):a<2^w:=by
    apply lt_of_le_of_lt _ Nat.lt_two_pow_self
    exact ab.le.trans (Nat.le_mul_of_pos_right _ hΛ)
  have top:=lt p.top (by dsimp[C];omega)
  have bot:=lt p.bot (by dsimp[C];omega)
  have k:=lt g.k (by dsimp[C];omega)
  have sum : Λ+p.top<w:=by
    have a:=Nat.le_mul_of_pos_right p.top hΛ
    dsimp [w,C];nlinarith only [a,hΛ,Nat.zero_le (p.bot*Λ),Nat.zero_le (g.k*Λ),Nat.zero_le (H*Λ)]
  have prod : n*p.top<2^w:=by
    calc n*p.top≤2^Λ*2^p.top:=Nat.mul_le_mul width Nat.lt_two_pow_self.le
         _=2^(Λ+p.top):=(pow_add ..).symm
         _<2^w:=Nat.pow_lt_pow_right (by decide) sum
  have size:n<2^w:=(Nat.le_mul_of_pos_right _ p.positiveTop).trans_lt prod
  have cc:H*Λ≤w:=Nat.mul_le_mul_right _ (by dsimp[C];omega)
  have sf:g.stages n<2^(w+1):=(stages.trans cc).trans_lt (by exact (Nat.lt_succ_self _).trans Nat.lt_two_pow_self)
  have nv:=fromNat_val w n size;have pv:=fromNat_val w p.top top
  have dv:=fromNat_val w p.bot bot;have kk:=fromNat_val w g.k k
  have out:=stage_count g (fromNat w n) (fromNat w p.top) (fromNat w p.bot) (fromNat w g.k)
    (by rwa [nv]) (by rw [dv];exact p.positiveBot) (by rw [pv,dv];exact PositiveRatio.fromRat_val v pos)
    kk (by rwa [nv,pv]) (by rwa [nv])
  simpa only [nv] using out
end MatchingPTAS.Resources.Serial
