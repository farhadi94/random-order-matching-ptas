import MatchingPTAS.CausalCallCensor
import MatchingPTAS.CausalCallController

/-! The exact prescribed rational interval probability is also the PMF
used by the concrete replay code. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources EndpointSample Concentration Finset
open scoped NNReal
variable {n m : ℕ}

set_option linter.deprecated false in
theorem calibrated_coin (q : ℚ) (h0 : 0≤q) (h1 : q≤1) (p : ℝ≥0) (hp : p≤1) (rate : (q:ℝ)=(p:ℝ)) :
    coin q=sampleCoin p hp := by
  have clip : clippedChance q=q := by simp [clippedChance,max_eq_right h0,min_eq_right h1]
  let a : ℝ≥0 := ⟨(clippedChance q : ℝ),by rw [clip];exact_mod_cast h0⟩
  have eq : a=p := NNReal.coe_injective (by change (clippedChance q:ℝ)=(p:ℝ);rwa [clip])
  have ha : a≤1 := eq ▸ hp
  have coinEq : coin q=PMF.bernoulli a ha := rfl
  rw [coinEq]
  subst p
  apply PMF.ext
  intro v
  rw [PMF.bernoulli_apply]
  cases v <;> rfl

theorem replay_calibrated (q : ℚ) (h0 : 0≤q) (h1 : q≤1)
    (p : ℝ≥0) (hp : p≤1) (rate : (q:ℝ)=(p:ℝ))
    (xs : List (Record n)) (code : Edge n ↪ Fin m) (unique : (xs.map Record.edge).Nodup)
    (out : List (Record n)) :
    ((replayCoins q xs) out).toReal=productMean (fun _ : Fin m=>sampleCoin p hp) (fun table =>
       if (xs.filter (fun x=>table (code x.edge))).reverse=out then (1:ℝ) else 0) := by
  rw [←calibrated_coin q h0 h1 p hp rate]
  exact replay_atom q xs code unique out

end MatchingPTAS.CausalCall
