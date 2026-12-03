import MatchingPTAS.CausalPublicSpace

/-! Convert the binary confidence parameter to the real logarithm in the manuscript. -/
namespace MatchingPTAS.CausalCall
open Resources WeightBlocks

theorem public_bits (Z E : ℕ) :
    ∃C : ℝ,0<C ∧ ∀(n B : ℕ),0<n→∀δ : ℝ,0<δ→δ≤1→
      let Λ:=logBudget n (confidenceBits δ)
      ((Z*n*Λ^E*(B+Λ):ℕ):ℝ)≤C*n*streamLog n δ^E*(B+streamLog n δ) := by
  let F:=(2:ℝ)+1/Real.log 2
  have one : 1≤F:=by
    dsimp [F]
    have h : 0≤1/Real.log 2:=by positivity
    linarith
  refine ⟨((Z:ℝ)+1)*F^E*F,by positivity,?_⟩
  intro n B hn δ hd small Λ
  let L:=streamLog n δ
  obtain ⟨pos,lim⟩:=confidence_scale n hn δ hd small
  have prec : (B:ℝ)+Λ≤F*(B+L):=by
    have be:=mul_le_mul_of_nonneg_right one (Nat.cast_nonneg (α:=ℝ) B)
    change (Λ:ℝ)≤F*L at lim
    linarith only [lim,be]
  push_cast
  calc
    _ ≤ ((Z:ℝ)+1)*n*(F*L)^E*(F*(B+L)):=by
      apply mul_le_mul _ prec (by positivity) (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) lim E) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _:=by rw [mul_pow];ring

end MatchingPTAS.CausalCall
