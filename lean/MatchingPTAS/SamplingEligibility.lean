import MatchingPTAS.SamplingLoadTransfer

/-! # Controlling the initial stage multiplier by the surrogate error -/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset
variable {n : ℕ}

/-- The L¹ error against the eligible indicator controls the sum of the
nonnegative physical neighbor scores even when most graph vertices are isolated. -/
theorem surrogate_total (C : Finset (Fin n)) (h : Fin n → ℝ) (L : ℝ)
    (error : ∑ v, |h v-eligible C v| ≤ L) : (∑ v, h v) ≤ n+L := by
  have point (v : Fin n) : h v ≤ 1+|h v-eligible C v| := by
    have hj : eligible C v ≤ 1 := by unfold eligible; split <;> norm_num
    linarith [le_abs_self (h v-eligible C v)]
  have H := Finset.sum_le_sum (s := univ) (fun v _ => point v)
  rw [Finset.sum_add_distrib] at H; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at H
  linarith

/-- With first degree scale `D₀=2 A₀ n`, the first stage weight is
`θ/(2n)`. This supplies the initial budget in the geometric-increment proof. -/
theorem initial_scaled_score (C : Finset (Fin n)) (h : Fin n → ℝ) (L θ : ℝ)
    (hL : L ≤ n) (hθ : 0 ≤ θ) (error : ∑ v, |h v-eligible C v| ≤ L) :
    (θ/(2*n))*(∑ v,h v) ≤ θ := by
  by_cases hn : n=0
  · simp [hn,hθ]
  · have pos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have bound : (∑ v,h v) ≤ 2*n := by linarith [surrogate_total C h L error]
    have hh := mul_le_mul_of_nonneg_left bound (div_nonneg hθ (by positivity : (0:ℝ) ≤ 2*n))
    rwa [div_mul_cancel₀ _ (by positivity : (2*(n:ℝ))≠0)] at hh

end MatchingPTAS.LoadTransfer
