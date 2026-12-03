import MatchingPTAS.SamplingNumericalBudget
import MatchingPTAS.SamplingCompleteLedger

/-! # The final comparison cutoff on the realized physical run

Take the output of the stage-by-stage score ledger and combine it with the
third-window counts on the very same state. This is the deterministic rank
premise of the joint acquisition theorem.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver
variable {n : ℕ}

theorem realized_cutoff (cfg : Config n) (N : ℕ) (d : Input n) (R K : ℕ → Finset (Edge n))
    (a : RankBudget n) (r : ℕ) (κ : ℚ) (pos : 0<κ) (ledger U A : ℝ)
    (Upos : 0≤U) (amount : 16+16*U/(κ:ℝ)≤A)
    (counts : (a.Cᶜ.card:ℝ)≤U*r) (exceptions : (a.E.card:ℝ)≤ledger)
    (regular : ∀ v ∉ a.E, cumulative cfg N d R (eligible a.C) v ≤ 3)
    (badMass : ∑ v ∈ a.E,cumulative cfg N d R (eligible a.C) v ≤ ledger)
    (simple : ∀ i,(d.training i).third.Nodup) (D low : ℕ → ℝ)
    (actual : ∀ i<N, thirdGraph cfg d.training i⊆K i) (prior : ∀ i<N,K i⊆stage cfg N d R i)
    (nonnegative : ∀ i,0≤cfg.size i) (threshold : ∀ i<N,0≤cfg.degreeLimit i)
    (scale : ∀ i<N,A≤(cfg.size i:ℝ)*D i)
    (few : ∀ i<N,((lowRemovalSet (K i) (thirdGraph cfg d.training i) (D i) (cfg.degreeLimit i)).card:ℝ)≤low i)
    (paid : ledger≤(κ:ℝ)*r/2) (lowTotal : (∑ i∈range N,low i) ≤ (κ:ℝ)*r/2)
    (rank : a.comparison.card≤r) (tol : 0≤a.tolerance ∧ a.tolerance≤κ)
    (early : ((a.comparison \ d.suffix.toFinset).card:ℚ)≤κ*r)
    (mask : ((a.F \ a.C).card:ℚ)≤2*κ*r)
    (est : a.scoreError≤4*κ*r) (missing : a.missingLoad≤κ*r) (exc : a.exceptionLoad≤κ*r) :
    (a.comparison.card:ℚ)/33-3*κ*r ≤ rankCutoff cfg N d a (κ*r) := by
  have kp : (0:ℝ)<κ := by exact_mod_cast pos
  have margin : 0≤A/4-3 := by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤16) Upos) kp.le]
  have charges := drive_degree_from_events cfg d.training N simple (stage cfg N d R) K actual prior
    a.C a.E D nonnegative threshold 3 ledger A (by norm_num) margin regular badMass scale low few
  exact normalized_cutoff_from_training cfg N d a r κ pos ledger (∑ i∈range N,low i) U A Upos amount
    counts (by linarith only [paid,lowTotal]) exceptions
    (by linarith [mul_nonneg kp.le (Nat.cast_nonneg r : (0:ℝ)≤r)]) charges rank tol early mask est missing exc

end MatchingPTAS.Acquisition
