import MatchingPTAS.CausalRankCutoff
import MatchingPTAS.ConfidenceAllocation

/-! One logarithmic confidence parameter pays for a fixed finite collection
of chronological failures and every logarithmic stage count. The resulting
rank cutoff is a fixed polynomial in the input and confidence logarithms. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources WeightBlocks

theorem log_vertices (n h : ℕ) : 1+(n:ℝ)≤Real.exp (logBudget n h) := by
  have v:=Nat.lt_pow_succ_log_self (b:=2) (by decide) n
  have upper : n+1≤2^logBudget n h := Nat.succ_le_of_lt
    (v.trans_le (Nat.pow_le_pow_right (by decide) (by unfold logBudget;omega)))
  calc
    1+(n:ℝ)≤(2:ℝ)^logBudget n h := by exact_mod_cast (show 1+n≤2^logBudget n h by omega)
    _ ≤ _ := by
      rw [←mul_one ((logBudget n h:ℕ):ℝ),Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)]) _

def riskLog (level n K : ℕ) := level+logBudget n 0+K

theorem risk_share {ι : Type*} [Fintype ι] (K n level : ℕ) (c : ι→ℝ) (total : ∑i,c i≤K) :
    1+(n:ℝ)≤Real.exp (riskLog level n K) ∧
    (∑i,c i*Real.exp (-(riskLog level n K:ℝ)))≤Real.exp (-(level:ℝ)) := by
  have logN : 1+(n:ℝ)≤Real.exp (riskLog level n K) := (log_vertices n 0).trans (Real.exp_le_exp.mpr (by exact_mod_cast (show logBudget n 0≤riskLog level n K by unfold riskLog;omega)))
  refine ⟨logN,?_⟩
  rw [←sum_mul]
  have k : (∑i,c i)≤Real.exp K := total.trans (by linarith only [Real.add_one_le_exp (K:ℝ)])
  apply (mul_le_mul_of_nonneg_right k (Real.exp_nonneg _)).trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold riskLog;push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) (logBudget n 0)]

theorem polynomial_rank_threshold (g : RankCutoff) (K A B : ℕ) (int : g.coefficient≤B) :
    ∃U : ℕ,∀n h ℓ,ℓ≤A*logBudget n h →
      g.value (riskLog ℓ n K)≤(U*logBudget n h^g.exponent:ℕ) := by
  let U:=B*(A+K+2)^g.exponent
  refine ⟨U,?_⟩
  intro n h ℓ target
  let Λ:=logBudget n h
  have one : 1≤Λ := Nat.succ_pos _
  have log0 : logBudget n 0≤Λ := by dsimp [Λ,logBudget];omega
  have budget : 1+riskLog ℓ n K≤(A+K+2)*Λ := by
    have k:=Nat.mul_le_mul_left K one
    dsimp only [riskLog];nlinarith only [k,one,target,log0]
  have real : 1+(riskLog ℓ n K:ℝ)≤((A+K+2)*Λ:ℕ) := by exact_mod_cast budget
  have p:=pow_le_pow_left₀ (by positivity : 0≤1+(riskLog ℓ n K:ℝ)) real g.exponent
  have grow:=mul_le_mul int p (by positivity) (Nat.cast_nonneg (α:=ℝ) B)
  simpa only [RankCutoff.value,U,Λ,Nat.cast_mul,mul_pow,Nat.cast_pow,mul_assoc] using grow

end MatchingPTAS.CausalCall
