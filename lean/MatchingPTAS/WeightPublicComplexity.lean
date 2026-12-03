import MatchingPTAS.WeightHorizonStartupCost
import MatchingPTAS.WeightPublicBitBound

/-! Translate uniform polynomial bounds on the public binary widths to the
asymptotic bounds in the statement of the theorem. -/
namespace MatchingPTAS.CausalCall
open Resources UnknownLength WeightBlocks

theorem public_peak_bound (p : Polynomial ℕ) :
    ∃(C : ℝ)(d : ℕ),0<C ∧ ∀n B : ℕ,0<n → ∀δ : ℝ,0<δ→δ≤1→
      let Λ:=logBudget n (confidenceBits δ)
      ((n*(B+Λ)*p.eval Λ:ℕ):ℝ)≤C*n*streamLog n δ^d*(B+streamLog n δ) := by
  obtain ⟨C,good,scale⟩:=public_bits (p.eval 1) p.natDegree
  refine ⟨C,p.natDegree,good,?_⟩
  intro n B hn δ hd one Λ
  have a:=Nat.mul_le_mul_left (n*(B+Λ)) (polynomial_power p Λ (Nat.succ_pos _))
  have b : n*(B+Λ)*p.eval Λ≤p.eval 1*n*Λ^p.natDegree*(B+Λ):=a.trans_eq (by ring)
  exact (Nat.cast_le (α:=ℝ).mpr b).trans (scale n B hn δ hd one)

theorem public_time_bound (p : Polynomial ℕ) :
    ∃(C : ℝ)(d : ℕ),0<C ∧ ∀n B : ℕ,0<n → ∀δ : ℝ,0<δ→δ≤1→
      let Λ:=logBudget n (confidenceBits δ)
      ((p.eval (n+B+Λ+1):ℕ):ℝ)≤C*((n:ℝ)+B+streamLog n δ)^d := by
  let F:=(2:ℝ)+1/Real.log 2
  let D:=p.natDegree
  have Fpos : 0<F:=by dsimp [F];positivity
  have f1 : 1≤F:=by
    dsimp [F]
    have z : 0≤1/Real.log 2:=by positivity
    linarith
  refine ⟨(((p.eval 1:ℕ):ℝ)+1)*(F+1)^D,D,by positivity,?_⟩
  intro n B hn δ hd one Λ
  let L:=streamLog n δ
  let x:=(n:ℝ)+B+L
  obtain ⟨low,fit⟩:=confidence_scale n hn δ hd one
  change (Λ:ℝ)≤F*L at fit
  have posX : 0≤x:=by change 1≤L at low;dsimp [x];linarith only [low,Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) B]
  have p1:=mul_le_mul_of_nonneg_right f1 (Nat.cast_nonneg (α:=ℝ) (n+B))
  have arg : (n:ℝ)+B+Λ+1≤(F+1)*x:=by
    push_cast at p1
    change 1≤L at low
    dsimp only [x];nlinarith only [p1,fit,low,Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) B]
  have raw:=polynomial_power p (n+B+Λ+1) (Nat.succ_pos _)
  have cost : ((p.eval (n+B+Λ+1):ℕ):ℝ)≤((p.eval 1:ℕ):ℝ)*((n:ℝ)+B+Λ+1)^D:=by exact_mod_cast raw
  apply cost.trans
  calc
    _ ≤ (((p.eval 1:ℕ):ℝ)+1)*((F+1)*x)^D := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) arg D) (by positivity) (by positivity)
      linarith
    _ = _ := by rw [mul_pow];ring

end MatchingPTAS.CausalCall
