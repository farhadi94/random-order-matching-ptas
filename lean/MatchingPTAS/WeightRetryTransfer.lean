import MatchingPTAS.CausalVerifiedAccuracy
import MatchingPTAS.WeightRetryTransferAbove

/-! A bounded-retry implementation of the known-horizon copy can be
installed directly in the one-pass algorithm. Only its event probability
at the true horizon is needed, even though many dependent weight blocks
and prefix guesses are processed together. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength WeightBlocks OuterCut
open scoped Classical

theorem retry_transfer (ε : ℝ) (positive : 0<ε) :
    let b:=max 20 ⌈11/ε⌉₊
    let W:=b^b
    ∃(τ : ℚ)(t : TuningInput W τ)(Q sRadius eRadius : ℕ),
      ∀n : ℕ,0<n→∀δ : ℝ,0<δ→δ≤1→
      let h:=confidenceBits δ
      let L:=level b n h
      let T:=publicThreshold t t.rounds n (h+1) b (t.errorCount t.rounds)
      ∀big : ℕ→Labeled n,
        (∀G : GraphInput n,IntegerInput G W →
          let model:=t.labeled t.rounds n (h+1) Q G.edges.card inputUnits
          (model.core.successProbability G (2*t.ε)).toReal-(1/2:ℝ)^(2*(L+1))≤
            ((big G.edges.card).core.successProbability G (2*t.ε)).toReal) →
        let A:=wrapped (le_max_left 20 ⌈11/ε⌉₊) n T sRadius eRadius h big
        ∀G : GraphInput n,(∀M∈(A.output G).support,Feasible G.edges M) ∧
          1-δ≤(A.successProbability G ε).toReal := by
  obtain ⟨τ,t,Q,s,e,transfer⟩:=retry_transfer_above ε positive
  exact ⟨τ,t,Q,s,e,transfer Q le_rfl⟩

end MatchingPTAS.CausalCall
