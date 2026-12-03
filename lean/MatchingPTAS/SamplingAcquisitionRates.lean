import MatchingPTAS.SamplingAcquisition

/-! # A uniform numerical choice for the final additive loss -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver
variable {n : ℕ}

/-- These linear error budgets suffice for additive loss 3κr at the original
comparison matching, including a κr downward deviation of the physical hash. -/
theorem normalized_accuracy (cfg : Config n) (N : ℕ) (d : Input n) (a : RankBudget n) (r : ℕ) (κ : ℚ) (hn : 0 ≤ κ)
    (size : a.comparison.card ≤ r) (tol : 0 ≤ a.tolerance ∧ a.tolerance ≤ κ)
    (early : (((a.comparison \ d.suffix.toFinset).card):ℚ) ≤ κ*r)
    (mask : (((a.F \ a.C).card):ℚ) ≤ 2*κ*r)
    (exceptional : (a.E.card:ℚ) ≤ κ*r)
    (degree : ((degreeDepartures cfg d.training N a.C).card:ℚ) ≤ 2*κ*r)
    (est : a.scoreError ≤ 4*κ*r) (missing : a.missingLoad ≤ κ*r) (heavy : a.exceptionLoad ≤ κ*r) :
    (a.comparison.card:ℚ)/33-3*κ*r ≤ rankCutoff cfg N d a (κ*r) := by
  have rank : (a.comparison.card:ℚ) ≤ r := by exact_mod_cast size
  have prod := mul_le_mul rank tol.2 tol.1 (Nat.cast_nonneg r : (0:ℚ)≤r)
  apply cutoff_from_errors
  nlinarith [mul_nonneg hn (Nat.cast_nonneg r : (0:ℚ) ≤ r)]

/-- A positive degree-departure payment converts the reverse eligible load
into a direct bound on the number of removed comparison vertices. -/
theorem normalized_degree_count {x exceptional reverse payment κr : ℝ} (positive : 0<payment)
    (charged : x*payment ≤ reverse+exceptional*payment) (few : exceptional≤κr)
    (small : reverse≤κr*payment) : x ≤ 2*κr := by
  apply (le_of_mul_le_mul_right _ positive)
  nlinarith [mul_le_mul_of_nonneg_right few positive.le]

end MatchingPTAS.Acquisition
