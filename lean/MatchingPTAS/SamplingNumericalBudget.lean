import MatchingPTAS.SamplingGeometricRates
import MatchingPTAS.SamplingAcquisitionRates

/-! # Explicit final choices for the size and matching estimates

All constants are independent of the vertex count and rank. The logarithmic
prefix deviation is absorbed by the large-rank condition. Only the terminal
degree scale enters the leading constant for the stored suffix.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver
variable {n : ℕ}

/-- Choosing A before the estimator suffices for the unweighted degree-removal
charge, independently of all constants in the estimator. -/
theorem sufficient_payment {κ r U A ledger low : ℝ} (hκ : 0<κ) (hr : 0≤r) (hU : 0≤U)
    (scale : 16+16*U/κ ≤ A) (small : ledger+low≤κ*r) (le : ledger≤κ*r)
    (count removed : ℝ) (outside : count≤U*r)
    (charge : removed*(A/4-3) ≤ count*3 + ledger + (ledger+low)*(A/4-3)) :
    removed≤2*κ*r := by
  have pay : 0<A/4-3 := by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤16) hU) hκ.le]
  have coeff : (16:ℝ)*U ≤ (A-16)*κ := (div_le_iff₀ hκ).mp (by linarith only [scale])
  rw [mul_assoc]
  apply normalized_degree_count (reverse:=count*3+ledger) pay charge small
  have p : 3*U+κ≤κ*(A/4-3) := by linarith only [coeff,hU,hκ]
  have q := mul_le_mul_of_nonneg_right p hr
  nlinarith only [q,outside,le]

/-- Final rank-account values using cap 3/2 and per-comparison tolerance κ.
All deterministic errors in the suffix-rank comparison have now been bounded
by the same chosen κ times the physical matching rank. -/
theorem normalized_cutoff_from_training (cfg : Config n) (N : ℕ) (d : Input n)
    (a : RankBudget n) (r : ℕ) (κ : ℚ) (pos : 0<κ) (ledger low U A : ℝ)
    (Upos : 0≤U) (amount : 16+16*U/(κ:ℝ)≤A)
    (counts : (a.Cᶜ.card:ℝ)≤U*r) (few : ledger+low≤(κ:ℝ)*r)
    (exceptional : (a.E.card:ℝ)≤ledger) (paid : ledger≤(κ:ℝ)*r)
    (charge : ((degreeDepartures cfg d.training N a.C).card:ℝ)*(A/4-3) ≤
      a.Cᶜ.card*3+ledger+((a.E.card:ℝ)+low)*(A/4-3))
    (rank : a.comparison.card≤r) (tolerance : 0≤a.tolerance ∧ a.tolerance≤κ)
    (early : ((a.comparison \ d.suffix.toFinset).card:ℚ)≤κ*r)
    (mask : ((a.F \ a.C).card:ℚ)≤2*κ*r)
    (est : a.scoreError≤4*κ*r) (missing : a.missingLoad≤κ*r) (exc : a.exceptionLoad≤κ*r) :
    (a.comparison.card:ℚ)/33-3*κ*r ≤ rankCutoff cfg N d a (κ*r) := by
  have rk : 0<(κ:ℝ) := by exact_mod_cast pos
  have pay : 0≤A/4-3 := by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤16) Upos) rk.le]
  have bigger := mul_le_mul_of_nonneg_right (add_le_add_left exceptional low) pay
  have ch : ((degreeDepartures cfg d.training N a.C).card:ℝ)*(A/4-3) ≤
      a.Cᶜ.card*3+ledger+(ledger+low)*(A/4-3) := by linarith only [charge,bigger]
  have bound := sufficient_payment rk (Nat.cast_nonneg r) Upos amount few paid _ _ counts ch
  exact normalized_accuracy cfg N d a r κ pos.le rank tolerance early mask (by exact_mod_cast exceptional.trans paid)
    (by exact_mod_cast bound) est missing exc

/-- Numerical tolerances for the physical full-rank and size certificates.
The prefix loss threshold t is chosen from the clock concentration theorem. -/
theorem fits_physical_accounts {κ r θ tol l1 ledger α t rate z : ℝ}
    (hr : 0≤r) (hk : 0<κ) (hk' : κ≤1/16) (nt : 0≤tol) (tolFit : tol≤κ)
    (hθ : 0≤θ) (θFit : θ≤1/8) (hα : 0≤α) (αFit : α≤κ/128)
    (ref : l1≤κ*r) (led : ledger≤κ*r/2) (covered : z≤2*r)
    (size : 2*t*rate≤κ*r/2) :
    1+tol+θ*(2+tol)≤3/2 ∧ 3*l1+ledger≤4*κ*r ∧
    8*α*(3*z+ledger)+2*t*rate≤κ*r := by
  have kt : tol≤1/16 := tolFit.trans hk'
  have load := mul_le_mul θFit (show 2+tol≤2+1/16 by linarith) (by linarith) (by norm_num : (0:ℝ)≤1/8)
  have rr := mul_nonneg hk.le hr
  have led' : ledger ≤r := by nlinarith only [led,mul_le_mul_of_nonneg_right hk' hr,hr]
  have m : 3*z+ledger ≤ 7*r := by linarith
  refine ⟨by linarith,by linarith,?_⟩
  have first := mul_le_mul_of_nonneg_left m (mul_nonneg (by norm_num : (0:ℝ)≤8) hα)
  have second := mul_le_mul_of_nonneg_right αFit hr
  linarith only [first,second,size,rr]

/-- The hash intensity is rank-linear once the terminal degree and the rate
constant have been fixed; no quantity in this bound depends on n. -/
theorem intensity_linear (N : ℕ) (a : RankBudget n) (s : SpaceBudget n) (r U J D T q : ℝ)
    (rp : 0≤r) (cover : (s.Z.card:ℝ)≤2*r) (out : (a.Cᶜ.card:ℝ)≤U*r)
    (cap : s.ordinaryCap=3) (exc : s.exceptional≤r) (rate : 0≤s.rateCap) (rate' : s.rateCap≤J)
    (term : 0≤s.scale N) (term' : s.scale N≤D) (last : s.tail N≤T*r)
    (sumTail : ∑ i∈range (N+1),(s.rateCap/s.scale i)*s.tail i≤q*r) :
    intensityBudget N a s ≤ (3*(2+U)+2+U*J+q+2*D+T)*r := by
  have c : ((s.Z∩a.C).card:ℝ) ≤ 2*r := (show ((s.Z∩a.C).card:ℝ)≤s.Z.card by exact_mod_cast Finset.card_le_card Finset.inter_subset_left).trans cover
  have x := mul_le_mul out rate' rate ((Nat.cast_nonneg _).trans out)
  have y := mul_le_mul cover term' term (mul_nonneg (by norm_num : (0:ℝ)≤2) rp)
  unfold intensityBudget; rw [cap]
  nlinarith only [x,y,c,out,exc,last,sumTail]

end MatchingPTAS.Acquisition
