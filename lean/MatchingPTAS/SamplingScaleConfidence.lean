import MatchingPTAS.SamplingStageTail
import MatchingPTAS.PolynomialBound

/-! Confidence accounting above and below the logarithmic degree threshold.
The rare-event estimate pays any prescribed inverse power of the degree.
Below the threshold, a polynomial lower bound on the matching number suffices
for bounded differences. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset

/-- Positive aggregate load entails that at least one vertex test failed. -/
theorem eventWeight_union {A : Type*} [Fintype A] {m n : ℕ} (μ : Fin m → PMF A)
    (w : Fin n → ℝ) (bad : Fin n → (Fin m → A) → Bool) {t ρ : ℝ} (ht : 0<t)
    (rare : ∀ v, productMean μ (fun z => if bad v z then 1 else 0) ≤ ρ) :
    productMean μ (fun z => if t ≤ eventWeight w bad z then 1 else 0) ≤ n*ρ := by
  classical
  let hit := fun v z => if bad v z then (1:ℝ) else 0
  have hhit v z : 0 ≤ hit v z := by dsimp [hit]; split <;> norm_num
  have pt (z) : (if t ≤ eventWeight w bad z then (1:ℝ) else 0) ≤ ∑ v, hit v z := by
    split
    · rename_i h
      obtain ⟨v,hv⟩ : ∃ v, bad v z = true := by
        by_contra! none
        have zero : eventWeight w bad z=0 := by simp [eventWeight,none]
        linarith
      calc
        _ = hit v z := (if_pos hv).symm
        _ ≤ _ := Finset.single_le_sum (fun v _ => hhit v z) (mem_univ v)
    · exact Finset.sum_nonneg (fun v _ => hhit _ _)
  apply (product_mono μ pt).trans
  rw [product_sum]
  simpa using Finset.sum_le_sum (s:=univ) (g:=fun _ => ρ) (fun v _ => rare v)

/-- Uniform over all later degrees. The threshold does not depend on n or r. -/
theorem rare_degree_budget (j : ℕ) {A : ℝ} (ha : 0≤A) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N → 2*Real.exp (-Real.sqrt N) * (A*(1+N)) ≤ 1/(2*(N:ℝ)^j) := by
  let b := j+2
  let k := 2*b
  obtain ⟨T,hT⟩ := exists_nat_gt (8*A*k.factorial+1)
  refine ⟨T,fun N hN => ?_⟩
  have hT' : (T:ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN1 : 1 ≤ (N:ℝ) := by linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) ha) (Nat.cast_nonneg k.factorial)]
  have hN0 : 0<(N:ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hpow : (Real.sqrt N)^k = (N:ℝ)^b := by rw [show k=2*b from rfl,pow_mul,Real.sq_sqrt hN0.le]
  have hfac : (N:ℝ)^b ≤ Real.exp (Real.sqrt N)*k.factorial := by
    rw [← hpow]
    exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (Real.sqrt_nonneg _) _)
  have hsmall : 8*A*k.factorial ≤ (N:ℝ) := by linarith
  have hsum : 1+(N:ℝ) ≤ 2*N := by linarith
  rw [Real.exp_neg,le_div_iff₀ (by positivity)]
  have ep := Real.exp_pos (Real.sqrt N)
  have comp : (2*(A*(1+N)))*(2*(N:ℝ)^j) ≤ Real.exp (Real.sqrt N) := by
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ)<k.factorial by positivity)
    apply le_trans _ hfac
    have step := mul_le_mul_of_nonneg_right hsum
      (show 0≤4*A*(N:ℝ)^j*(k.factorial:ℝ) by positivity)
    have large := mul_le_mul_of_nonneg_right hsmall
      (show 0≤(N:ℝ)^(j+1) by positivity)
    dsimp [b]
    rw [show j+2=(j+1)+1 by omega,pow_succ,pow_succ]
    rw [pow_succ] at large
    linarith only [step,large]
  calc
    _ = ((2*(A*(1+N)))*(2*(N:ℝ)^j)) / Real.exp (Real.sqrt N) := by ring
    _ ≤ 1 := (div_le_one ep).mpr comp

end MatchingPTAS.Concentration
