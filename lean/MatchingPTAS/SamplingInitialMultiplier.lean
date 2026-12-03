import MatchingPTAS.SamplingConcreteScales
import MatchingPTAS.SamplingEligibility

/-! # Choosing the top degree scale without knowing the matching rank -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer

theorem top_scaled_score {n : ℕ} (C : Finset (Fin n)) (h : Fin n → ℝ) (A θ D₀ ratio : ℚ)
    (tol : ℝ) (hd : 0<D₀) (ha : 0≤A) (slow : 0<θ) (top : (2*A*n/θ:ℚ)≤D₀)
    (accurate : ∑ v,|h v-eligible C v|≤tol) (small : tol≤n) :
    (physicalSize A D₀ ratio 0:ℝ)*(∑ v,h v)≤(θ:ℝ) := by
  have maxh := surrogate_total C h tol accurate
  have d : (0:ℝ)<D₀ := by exact_mod_cast hd
  have ar : (0:ℝ)≤A := by exact_mod_cast ha
  have lim : 2*(A:ℝ)*n ≤ D₀*(θ:ℝ) := by exact_mod_cast (div_le_iff₀ slow).mp top
  simp only [physicalSize,pow_zero,mul_one,Rat.cast_div]
  rw [div_mul_eq_mul_div,div_le_iff₀ d]
  nlinarith only [mul_le_mul_of_nonneg_left (show ∑ v,h v≤2*n by linarith) ar,lim]

/-- This integer argument for the horizon depends only on the number of
vertices and the chosen fixed constants. -/
def initialTop (n : ℕ) (A θ : ℚ) : ℕ := max n ⌈2*A*n/θ⌉₊

theorem initialTop_bounds (n : ℕ) (A θ : ℚ) :
    n≤ initialTop n A θ ∧ 2*A*n/θ≤(initialTop n A θ:ℚ) :=
  ⟨le_max_left _ _,(Nat.le_ceil _).trans (by exact_mod_cast le_max_right n ⌈2*A*n/θ⌉₊)⟩

end MatchingPTAS.Acquisition
