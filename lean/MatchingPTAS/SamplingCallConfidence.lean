import MatchingPTAS.SamplingLargeRank
import MatchingPTAS.ResourceCopies

/-! The explicit rank and overflow estimate for a call can be set to any
exponential confidence using only a linear increase in the public logarithm. -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Resources

theorem Design.log_stages (g : Design) : ∃K : ℕ,∀n h,g.stages n≤K*logBudget n h := by
  let u := max 1 ⌈2*g.A/(g.ratio-1)⌉₊
  refine ⟨g.k*(u+1),?_⟩
  intro n h
  let Λ := logBudget n h
  have pos : 0<Λ := Nat.succ_pos _
  have one : 1≤u := le_max_left _ _
  have scalar : 2*g.A/(g.ratio-1)≤(u:ℚ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈2*g.A/(g.ratio-1)⌉₊)
  have top : g.top n ≤ u*n := by
    apply max_le (by simpa using Nat.mul_le_mul_right n one)
    apply Nat.ceil_le.mpr
    have scale := mul_le_mul_of_nonneg_right scalar (Nat.cast_nonneg (α:=ℚ) n)
    push_cast
    convert scale using 1 <;> ring
  have nbound : n<2^Λ := (Nat.lt_pow_succ_log_self (by decide) n).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [Λ,logBudget];omega))
  have up : g.top n<2^(u+Λ) := top.trans_lt (by
    rw [pow_add]
    exact (Nat.mul_le_mul_right n u.lt_two_pow_self.le).trans_lt (Nat.mul_lt_mul_of_pos_left nbound (by positivity)))
  have bound : Nat.log 2 (g.top n)<u+Λ := by
    by_cases nonempty : g.top n=0
    · rw [nonempty,Nat.log_zero_right];omega
    · exact Nat.log_lt_of_lt_pow nonempty up
  have pay : u≤u*Λ := by simpa using Nat.mul_le_mul_left u pos
  have ent : 1+Nat.log 2 (g.top n)≤(u+1)*Λ := by nlinarith only [bound,pay]
  simpa only [Design.stages,mul_assoc] using Nat.mul_le_mul_left g.k ent

def confidenceForCall (K Λ h : ℕ) := h+2*Λ+(11+9*K)

theorem call_failure_budget (K Λ n S h : ℕ) (r κ : ℝ) (width : n≤2^Λ) (stages : S≤K*Λ)
    (rank : (confidenceForCall K Λ h:ℝ)≤r) (accurate : (confidenceForCall K Λ h:ℝ)≤κ^2*r) :
    let ℓ := confidenceForCall K Λ h
    (4+5*(n:ℝ)+S*(5+4*n))*Real.exp (-(ℓ:ℝ))+
      (Real.exp (-κ^2*r)+Real.exp (-r))≤Real.exp (-(h:ℝ)) := by
  intro ℓ
  let c : ℕ := 11+9*K
  let E := Real.exp (Λ:ℝ)
  have e : 1≤E := Real.one_le_exp (Nat.cast_nonneg _)
  have linear_bound : (Λ:ℝ)≤E := by linarith only [Real.add_one_le_exp (Λ:ℝ)]
  have log2 : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have cover : (n:ℝ)≤E := (by exact_mod_cast width : (n:ℝ)≤(2:ℝ)^Λ).trans <| by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg Λ))
  have step : (S:ℝ)≤K*E := (by exact_mod_cast stages : (S:ℝ)≤(K:ℝ)*Λ).trans
    (mul_le_mul_of_nonneg_left linear_bound (Nat.cast_nonneg _))
  have count : (4+5*(n:ℝ)+S*(5+4*n))+2≤(c:ℝ)*E^2 := by
    have row : 5+4*(n:ℝ)≤9*E := by linarith
    have jobs := mul_le_mul step row (by positivity) (by positivity : 0≤(K:ℝ)*E)
    have sq := mul_le_mul_of_nonneg_left e (by linarith : 0≤E)
    dsimp [c];push_cast;nlinarith only [cover,e,sq,jobs]
  have tail := Real.exp_le_exp.mpr (by linarith only [accurate] : -κ^2*r≤-(ℓ:ℝ))
  have last := Real.exp_le_exp.mpr (neg_le_neg rank)
  have cheap : (c:ℝ)≤Real.exp (c:ℝ) := by linarith only [Real.add_one_le_exp (c:ℝ)]
  calc
    _ ≤ ((4+5*(n:ℝ)+S*(5+4*n))+2)*Real.exp (-(ℓ:ℝ)) := by linarith only [tail,last]
    _ ≤ ((Real.exp (c:ℝ))*E^2)*Real.exp (-(ℓ:ℝ)) := mul_le_mul_of_nonneg_right
      (count.trans (mul_le_mul_of_nonneg_right cheap (sq_nonneg _))) (Real.exp_pos _).le
    _ = _ := by
      dsimp only [E];rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
      congr 1;dsimp [ℓ,confidenceForCall,c];push_cast;ring

end MatchingPTAS.Acquisition
