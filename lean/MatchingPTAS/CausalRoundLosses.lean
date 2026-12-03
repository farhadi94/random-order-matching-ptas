import MatchingPTAS.CausalRankCutoff
import MatchingPTAS.CausalTunedDuration

/-! All endpoint and moment errors use the same input-independent
rank cutoff at confidence e^{-x}. The proof applies also to empty archives. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources PriceRound OuterCut Acquisition EndpointSample Concentration
open scoped NNReal Classical
variable {W : ℕ} {τ : ℚ} (t : TuningInput W τ)

theorem moment_rescale (n x : ℕ) (logn : 1+(n:ℝ)≤Real.exp x) :
    (1+2*(n:ℝ))*Real.exp (-(2*(x:ℝ)+2))≤Real.exp (-(x:ℝ)) := by
  have two : (2:ℝ)≤Real.exp 2 := by linarith only [Real.add_one_le_exp (2:ℝ)]
  have h := mul_le_mul logn two (by norm_num : (0:ℝ)≤2) (Real.exp_nonneg _)
  rw [←Real.exp_add] at h
  have le : 1+2*(n:ℝ)≤Real.exp ((x:ℝ)+2) := by linarith only [h]
  apply (mul_le_mul_of_nonneg_right le (Real.exp_nonneg _)).trans_eq
  rw [←Real.exp_add];congr 1;ring

theorem TuningInput.outer_ball_risk (I : ℕ) (o : Fin (outerRounds t.gain)) {n m : ℕ}
    (e : Fin m→Edge n) (r : ℝ) (x : ℕ) (logn : 1+(n:ℝ)≤Real.exp x)
    (sparse : (m:ℝ)≤((t.outerFactor I o+1:ℕ):ℝ)*r) (gate : (t.rankGate I).value x≤r) :
    let y:=t.outerAt I o
    let mark:=outerMark t.ε t.positive W t.weight (t.outerFactor I o) t.time t.duration
    productMean (fun _=>sampleCoin mark.prob mark.atMostOne) (fun z=>
      if y.moment*r<ballCost (clear (coveredVertices (hits e z)) (univ.image e)) (y.seedTime*(y.seedLimit+1)+1+2)
      then 1 else 0)≤Real.exp (-(x:ℝ)) := by
  intro y mark
  let old:=outer_moment (y.seedTime*(y.seedLimit+1)+1+2) mark.prob mark.positive mark.atMostOne
    (((t.outerFactor I o)+1:ℕ):ℝ) (by positivity)
  have rank:=(t.rank_gate_outer I o x r (by positivity) gate).1
  have scaled : (old.choose_spec.choose)*(1+((2*x+2:ℕ):ℝ))^old.choose_spec.choose_spec.choose≤r := by
    rw [show ((2*x+2:ℕ):ℝ)=2*(x:ℝ)+2 by push_cast;rfl]
    exact rank
  have risk:=old.choose_spec.choose_spec.choose_spec.2.2 (ℓ:=2*x+2) e r (by omega) sparse scaled
  apply risk.trans
  push_cast
  exact moment_rescale n x logn

theorem TuningInput.inner_mark_risk (I : ℕ) (o : Fin (outerRounds t.gain)) (i : Fin I) {n m : ℕ}
    (e : Fin m→Edge n) (r : ℝ) (x : ℕ) (rp : 0≤r)
    (sparse : (m:ℝ)≤((t.innerFactor I o i+1:ℕ):ℝ)*r) (gate : (t.rankGate I).value x≤r) :
    let y:=t.innerAt I o i
    let out:=t.outerAt I o
    let gain:=gain_choice W t.weight (τ:ℝ) t.time t.grid t.duration
    let mark:=innerMark out t.tolerance t.tolPos (t.innerFactor I o i) gain.choose gain.choose_spec.1 t.time t.duration
    productMean (fun _=>sampleCoin mark.prob mark.atMostOne) (fun z=>
      if t.tolerance out.moment*r<((EligibilityStability.removed (univ.image e) (hits e z) y.degree).card:ℝ)
      then 1 else 0)≤Real.exp (-(x:ℝ)) := by
  intro y out gain mark
  have rank:=(t.rank_gate_inner I o i x r (by positivity) gate).2
  have budget : 16*(x:ℝ)≤t.tolerance out.moment*r := by linarith only [rank,Nat.cast_nonneg (α:=ℝ) x]
  exact mark.toTrimTuning.conditional_loss _ _ _ mark.valid e r x budget sparse rp

end MatchingPTAS.CausalCall
