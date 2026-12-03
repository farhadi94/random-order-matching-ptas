import MatchingPTAS.CausalAllWeightsSpace
import MatchingPTAS.PublicConfidence
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Between-record storage in the parameters used by the theorem: the
precision of the original rational weights and log(2n/δ). -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources WeightBlocks

def streamLog (n : ℕ) (δ : ℝ) := 1+Real.log (2*n/δ)

theorem confidence_scale (n : ℕ) (hn : 0<n) (δ : ℝ) (hd : 0<δ) (one : δ≤1) :
    1≤streamLog n δ ∧ (logBudget n (confidenceBits δ):ℝ)≤(2+1/Real.log 2)*streamLog n δ := by
  have p : (0:ℝ)<n := by exact_mod_cast hn
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have ln : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have lp : 0≤Real.log (1/δ) := Real.log_nonneg ((one_le_div hd).mpr one)
  have l:=Real.natLog_le_logb n 2
  change (Nat.log 2 n:ℝ)≤Real.log n/Real.log (2:ℕ) at l
  norm_num only [Nat.cast_ofNat] at l
  have c:=(confidence_bits δ hd one).2
  have eq : streamLog n δ=1+Real.log 2+Real.log n+Real.log (1/δ) := by
    rw [streamLog,Real.log_div (by positivity) hd.ne',Real.log_mul (by norm_num) p.ne',
      Real.log_div one_ne_zero hd.ne',Real.log_one];ring
  have mag : 1≤streamLog n δ := by rw [eq];linarith
  refine ⟨mag,?_⟩
  have small : (Real.log n+Real.log (1/δ))/Real.log 2≤streamLog n δ/Real.log 2 :=
    div_le_div_of_nonneg_right (by rw [eq];linarith) l2.le
  rw [add_div] at small
  unfold logBudget
  push_cast
  rw [add_mul,div_mul_eq_mul_div,one_mul]
  linarith only [l,c,small,mag]

theorem all_weight_public_space {b : ℕ} (hb : 20≤b) {τ : ℚ} (t : TuningInput (b^b) τ) (I Q K : ℕ) :
    ∃C : ℝ,∃E : ℕ,0<C ∧ ∀(n B sRadius eRadius : ℕ),0<n → ∀δ : ℝ,0<δ → δ≤1 →
      let h:=confidenceBits δ
      let T:=publicThreshold t I n h b K
      let big:=fun N=>t.labeled I n h Q N inputUnits
      let M:=wrapped hb n T sRadius eRadius h big
      ∃bits : ℕ,(bits:ℝ)≤C*n*streamLog n δ^E*(B+streamLog n δ) ∧
        Nonempty (InputStates M B (n*n) ↪ Fin (2^bits)) := by
  obtain ⟨Z,E,space⟩:=all_weight_space hb t I Q K
  let A:=(2:ℝ)+1/Real.log 2
  have one : 1≤A := by
    have pos:=Real.log_pos (by norm_num : (1:ℝ)<2)
    dsimp [A];have j : 0≤1/Real.log 2 := by positivity
    linarith
  refine ⟨((Z:ℝ)+1)*A^E*A,E,by positivity,?_⟩
  intro n B sRadius eRadius hn δ hd small h T big M
  let Λ:=logBudget n h
  let L:=streamLog n δ
  obtain ⟨pos,lim⟩:=confidence_scale n hn δ hd small
  have prec : (B:ℝ)+Λ≤A*(B+L) := by
    have be:=(mul_le_mul_of_nonneg_right one (Nat.cast_nonneg (α:=ℝ) B))
    change (Λ:ℝ)≤A*L at lim
    linarith only [lim,be]
  refine ⟨Z*n*Λ^E*(B+Λ),?_,space n B h sRadius eRadius hn⟩
  push_cast
  calc
    _ ≤ ((Z:ℝ)+1)*n*(A*L)^E*(A*(B+L)) := by
      apply mul_le_mul _ prec (by positivity) (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) lim E) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [mul_pow];ring

end MatchingPTAS.CausalCall
