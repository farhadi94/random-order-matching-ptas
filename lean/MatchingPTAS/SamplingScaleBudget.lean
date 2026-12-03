import MatchingPTAS.SamplingFirstFailure
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals

/-! # Finite budgets on a descending geometric degree schedule

The ordinary cost remaining after a first error is linear in the number of
subsequent stages. Exponentially decreasing weights in reverse stage order
sum this cost uniformly in the number of stages.
-/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset

private theorem geo (N : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    ∑ i ∈ range N, x^(N-1-i) ≤ (1-x)⁻¹ := by
  rw [Finset.sum_range_reflect (fun k => x^k), ← tsum_geometric_of_lt_one hx hx']
  exact (summable_geometric_of_lt_one hx hx').sum_le_tsum _ (fun i _ => pow_nonneg hx i)

private theorem linear_geo (N : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    ∑ i ∈ range N, ((N-1-i:ℕ):ℝ)*x^(N-1-i) ≤ x/(1-x)^2 := by
  have hn : ‖x‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hx] using hx'
  rw [Finset.sum_range_reflect (fun k => (k:ℝ)*x^k), ← tsum_coe_mul_geometric_of_norm_lt_one hn]
  exact (hasSum_coe_mul_geometric_of_norm_lt_one hn).summable.sum_le_tsum _ (fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx k))

theorem decreasing_error_sum (N : ℕ) (e : ℕ → ℝ) (E x : ℝ) (hE : 0 ≤ E) (hx : 0 ≤ x) (hx' : x < 1)
    (he : ∀ i < N, e i ≤ E*x^(N-1-i)) : prefixLoad e N ≤ E/(1-x) := by
  change (∑ i ∈ range N, e i) ≤ _
  calc
    _ ≤ ∑ i ∈ range N, E*x^(N-1-i) := Finset.sum_le_sum (fun i hi => he i (mem_range.mp hi))
    _ = _ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (geo N x hx hx') hE

private theorem tail_le_steps (N i : ℕ) (a D : ℕ → ℝ) (A : ℝ) (h : ∀ j < N, a j*D j ≤ A) :
    tailAllowance a D N i ≤ (N-i:ℕ)*A := by
  unfold tailAllowance; rw [← Finset.sum_filter]
  have eq : (range N).filter (fun j => i ≤ j) = Ico i N := by ext; simp; omega
  rw [eq]; calc
    _ ≤ ∑ _ ∈ Ico i N, A := Finset.sum_le_sum (fun j hj => h j (Finset.mem_Ico.mp hj).2)
    _ = _ := by simp

/-- First-error cost plus heavy-degree cost under two descending geometric budgets.
The two amplitudes can scale linearly with the matching number. -/
theorem geometric_first_failure_budget (N : ℕ) (a D b T : ℕ → ℝ) (M A B C x y : ℝ)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : 0 ≤ x) (hx' : x < 1) (hy : 0 ≤ y) (hy' : y < 1)
    (hscale : ∀ i < N, 0 ≤ a i*D i ∧ a i*D i ≤ A)
    (hb : ∀ i < N, b i ≤ B*x^(N-1-i)) (hT : ∀ i < N, a i*T i ≤ C*y^(N-1-i)) :
    (∑ i ∈ range N, b i*(1+M+tailAllowance a D N i)) + (∑ j ∈ range N, a j*T j) ≤
      B*((1+M+A)/(1-x) + A*x/(1-x)^2) + C/(1-y) := by
  have hpoint (i : ℕ) (hi : i < N) : b i*(1+M+tailAllowance a D N i) ≤
      B*((1+M+A)*x^(N-1-i) + A*((N-1-i:ℕ):ℝ)*x^(N-1-i)) := by
    have hn : 0 ≤ tailAllowance a D N i := Finset.sum_nonneg (fun j hj => by split <;> first | exact (hscale j (mem_range.mp hj)).1 | exact le_rfl)
    have ht := tail_le_steps N i a D A (fun j hj => (hscale j hj).2)
    have hi' : (N-i:ℕ) = (N-1-i)+1 := by omega
    rw [hi'] at ht; push_cast at ht
    calc
      _ ≤ (B*x^(N-1-i))*(1+M+tailAllowance a D N i) := mul_le_mul_of_nonneg_right (hb i hi) (by linarith)
      _ ≤ (B*x^(N-1-i))*(1+M+(((N-1-i:ℕ):ℝ)+1)*A) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hB (pow_nonneg hx _))
      _ = _ := by ring
  have hbase := Finset.sum_le_sum (s := range N) (fun i hi => hpoint i (mem_range.mp hi))
  have hsum : (∑ i ∈ range N, B*((1+M+A)*x^(N-1-i)+A*((N-1-i:ℕ):ℝ)*x^(N-1-i))) ≤
      B*((1+M+A)/(1-x)+A*x/(1-x)^2) := by
    simp_rw [mul_assoc A]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hB; apply add_le_add
    · simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (geo N x hx hx') (by linarith : 0 ≤ 1+M+A)
    · convert mul_le_mul_of_nonneg_left (linear_geo N x hx hx') hA using 1; ring
  exact add_le_add (hbase.trans hsum) (decreasing_error_sum N (fun i => a i*T i) C y hC hy hy' hT)

end MatchingPTAS.LoadTransfer
