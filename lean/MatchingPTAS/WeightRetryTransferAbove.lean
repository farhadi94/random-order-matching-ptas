import MatchingPTAS.CausalVerifiedAccuracy
import MatchingPTAS.WeightRetryBudget
import MatchingPTAS.CausalGuardHeadroom

/-! A bounded-retry implementation of the known-horizon copy can be
installed directly in the one-pass algorithm. Only its event probability
at the true horizon is needed, even though many dependent weight blocks
and prefix guesses are processed together. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength WeightBlocks OuterCut
open scoped Classical

theorem retry_transfer_above (ε : ℝ) (positive : 0<ε) :
    let b:=max 20 ⌈11/ε⌉₊
    let W:=b^b
    ∃(τ : ℚ)(t : TuningInput W τ)(Q₀ sRadius eRadius : ℕ),
      ∀Q : ℕ,Q₀≤Q → ∀n : ℕ,0<n→∀δ : ℝ,0<δ→δ≤1→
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
  intro b W
  have hb : 20≤b:=le_max_left _ _
  have hW : 0<W:=pow_pos (by omega) _
  let η:=1/(2*(b:ℝ))
  obtain ⟨pos,small,split⟩:=weight_accuracy_split b hb
  obtain ⟨τ,t,precision,known⟩:=large_rank_accuracy η pos small W hW
  obtain ⟨Q₀,valid⟩:=t.guard_success_above t.rounds
  obtain ⟨s,e,wrapper⟩:=all_inputs_from_large ε positive
  refine ⟨τ,t,Q₀,s,e,?_⟩
  intro Q enough n hn δ hd one h L T big branches
  apply wrapper n T h δ hd (confidence_bits δ hd one).1 big
  intro G integer P feasible best rank
  obtain ⟨w,bounds,src,weights⟩:=integer_table G W integer
  have castRank : (T:ℝ)≤(P.card:ℝ):=by exact_mod_cast rank.le
  have gate:=(public_gate_le t t.rounds n (h+1) b (t.errorCount t.rounds)).trans castRank
  have ideal:=known n (level b n (h+1)) hn G P w feasible best bounds src weights gate
  let model:=t.labeled t.rounds n (h+1) Q G.edges.card inputUnits
  have eq : (model.core.successProbability G (2*t.ε)).toReal=
      (((t.fixed n).runGuard (cap:=t.capacity t.rounds n) G.records.card inputUnits shapeGuard).successProbability G (2*t.ε)).toReal := by
    dsimp only [model]
    rw [←records_card G]
    exact congrArg ENNReal.toReal (valid Q enough hn (h+1) G inputUnits _)
  have uncap:=ideal.trans_eq eq.symm
  rw [next_level] at uncap
  have sim:=branches G integer
  have budget:=retry_share L
  have paid : 1-Real.exp (-(L:ℝ))≤((big G.edges.card).core.successProbability G (2*t.ε)).toReal:=by
    change (model.core.successProbability G (2*t.ε)).toReal-_≤_ at sim
    change 1-Real.exp (-((L+1:ℕ):ℝ))≤(model.core.successProbability G (2*t.ε)).toReal at uncap
    linarith only [budget,uncap,sim]
  exact paid.trans (success_monotone _ G _ _ (by rw [precision];exact split))

end MatchingPTAS.CausalCall
