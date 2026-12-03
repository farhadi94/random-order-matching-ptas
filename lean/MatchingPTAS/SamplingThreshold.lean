import MatchingPTAS.SamplingLoadTransfer

/-! # Cumulative loads under the stopping rule

The estimate may be signed. A live vertex has observed prefix load at most one,
and after it stops its true increments vanish. Only its last positive increment
can overshoot the threshold.
-/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset

def prefixLoad (f : ℕ → ℝ) (t : ℕ) := ∑ i ∈ range t, f i

/-- The geometric increase in stage weights controls one true increment, because
the true neighbor count is nonincreasing as the candidate graph shrinks. -/
theorem increment_bound (a g : ℕ → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (ha : ∀ i, 0 ≤ a i)
    (schedule : ∀ i, a i = a 0 + θ * prefixLoad a i) (initial : ∀ i, a 0*g i ≤ θ)
    (hg : Antitone g) (i : ℕ) : a i*g i ≤ θ*(1+prefixLoad (fun j => a j*g j) i) := by
  have pre : prefixLoad a i * g i ≤ prefixLoad (fun j => a j*g j) i := by
    unfold prefixLoad; rw [Finset.sum_mul]; apply Finset.sum_le_sum
    intro j hj; exact mul_le_mul_of_nonneg_left (hg (Nat.le_of_lt (mem_range.mp hj))) (ha j)
  calc
    _ = a 0*g i + θ*(prefixLoad a i * g i) := by rw [schedule i]; ring
    _ ≤ θ + θ*prefixLoad (fun j => a j*g j) i := add_le_add (initial i) (mul_le_mul_of_nonneg_left pre hθ)
    _ = _ := by ring

/-- On every good prefix the signed cumulative error is bounded by the sum of
the allowed absolute errors. -/
theorem prefix_error (truth obs tol : ℕ → ℝ) (N t : ℕ) (ht : t ≤ N)
    (htol : ∀ i, 0 ≤ tol i) (good : ∀ i < t, |truth i - obs i| ≤ tol i) :
    |prefixLoad truth t - prefixLoad obs t| ≤ prefixLoad tol N := by
  unfold prefixLoad; rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i hi => good i (mem_range.mp hi))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.mpr ((mem_range.mp hi).trans_le ht)) (fun i _ _ => htol i)))

/-- Uniform true-load cap up to the first exceptional stage. `live` follows from
removing a vertex the first time its observed cumulative load reaches one. -/
theorem stopped_prefix_upper (truth obs tol : ℕ → ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (htol : ∀ i, 0 ≤ tol i) (N t : ℕ) (ht : t ≤ N)
    (inc : ∀ i < N, truth i ≤ θ*(1+prefixLoad truth i))
    (live : ∀ i < N, truth i ≠ 0 → prefixLoad obs i ≤ 1)
    (good : ∀ i < t, |truth i - obs i| ≤ tol i) :
    prefixLoad truth t ≤ 1+prefixLoad tol N + θ*(2+prefixLoad tol N) := by
  have hT : 0 ≤ prefixLoad tol N := Finset.sum_nonneg (fun i _ => htol i)
  induction t with
  | zero =>
    rw [show prefixLoad truth 0 = 0 by simp [prefixLoad]]
    nlinarith [mul_nonneg hθ (by linarith : 0 ≤ 2+prefixLoad tol N)]
  | succ t ih =>
    have htN : t < N := by omega
    have goodpre : ∀ j < t, |truth j-obs j| ≤ tol j := fun j hj => good j (by omega)
    have heq : prefixLoad truth (t+1) = prefixLoad truth t + truth t := Finset.sum_range_succ _ _
    rw [heq]
    by_cases hz : truth t = 0
    · rw [hz, add_zero]; exact ih htN.le goodpre
    · have he := (abs_le.mp (prefix_error truth obs tol N t htN.le htol goodpre)).2
      have p := live t htN hz
      have hh : prefixLoad truth t ≤ 1+prefixLoad tol N := by linarith
      have hstep := inc t htN
      nlinarith [mul_nonneg hθ (sub_nonneg.mpr hh)]

/-- A correctly estimated hitting stage certifies the lower true-load bound. -/
theorem stopped_prefix_lower (truth obs tol : ℕ → ℝ) (N t : ℕ) (ht : t ≤ N)
    (htol : ∀ i, 0 ≤ tol i) (good : ∀ i < t, |truth i - obs i| ≤ tol i)
    (hit : 1 ≤ prefixLoad obs t) : 1-prefixLoad tol N ≤ prefixLoad truth t := by
  have h := (abs_le.mp (prefix_error truth obs tol N t ht htol good)).1; linarith

end MatchingPTAS.LoadTransfer
