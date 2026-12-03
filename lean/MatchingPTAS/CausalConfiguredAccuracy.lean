import MatchingPTAS.CausalSparseScheme
import MatchingPTAS.CausalGuardedSuccess
import MatchingPTAS.CausalProgramFaults

/-! Transfer a dense known-length accuracy bound with the public
chronological confidence allocation to the actual all-weights machine.
The parameter choices include the unknown length and range reductions. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset UnknownLength WeightBlocks OuterCut
open scoped Classical

theorem configured_accuracy (ε : ℝ) (positive : 0<ε) :
    let b:=max 20 ⌈11/ε⌉₊
    let W:=b^b
    ∀{τ : ℚ}(t : TuningInput W τ),2*t.ε≤1-(1-1/(b:ℝ))^2 →
    (∀(n level : ℕ),0<n→∀(G : GraphInput n)(P : Finset (Edge n))(w : Edge n→ℕ),
      Feasible G.edges P→(∀Q,Feasible G.edges Q→Q.card≤P.card)→
      (∀e∈G.edges,1≤w e ∧ w e≤W)→(∀e∈G.edges,G.w e=(w e:ℚ))→(∀v∈G.records,inputUnits v=w v.edge)→
      (t.rankGate t.rounds).value (riskLog level n (t.errorCount t.rounds))≤P.card →
      1-Real.exp (-(level:ℝ))≤(((t.fixed n).runGuard (cap:=t.capacity t.rounds n) G.records.card inputUnits shapeGuard).successProbability G (2*t.ε)).toReal) →
    ∃Q sRadius eRadius : ℕ,∃C : ℝ,∃E : ℕ,0<C ∧
      ∀(n B : ℕ),0<n→∀δ : ℝ,0<δ→δ≤1→
      let h:=confidenceBits δ
      let T:=publicThreshold t t.rounds n h b (t.errorCount t.rounds)
      let A:=wrapped (le_max_left 20 ⌈11/ε⌉₊) n T sRadius eRadius h (fun N=>t.labeled t.rounds n h Q N inputUnits)
      (∃bits : ℕ,(bits:ℝ)≤C*n*streamLog n δ^E*(B+streamLog n δ) ∧ Nonempty (InputStates A B (n*n) ↪ Fin (2^bits))) ∧
      ∀G : GraphInput n,(∀M∈(A.output G).support,Feasible G.edges M) ∧ 1-δ≤(A.successProbability G ε).toReal := by
  intro b W τ t accuracy known
  have hb : 20≤b:=le_max_left _ _
  obtain ⟨Q,valid⟩:=t.guard_success t.rounds
  obtain ⟨sRadius,eRadius,wrapper⟩:=all_inputs_from_large ε positive
  obtain ⟨C,E,pos,space⟩:=all_weight_public_space hb t t.rounds Q (t.errorCount t.rounds)
  refine ⟨Q,sRadius,eRadius,C,E,pos,?_⟩
  intro n B hn δ hd one h T A
  refine ⟨space n B sRadius eRadius hn δ hd one,?_⟩
  apply wrapper n T h δ hd (confidence_bits δ hd one).1
  intro G integer P feasible best rank
  obtain ⟨w,bounds,src,weights⟩:=integer_table G W integer
  let L:=level b n h
  have castRank : (T:ℝ)≤(P.card:ℝ):=by exact_mod_cast rank.le
  have guard:=(public_gate_le t t.rounds n h b (t.errorCount t.rounds)).trans castRank
  have ideal:=known n L hn G P w feasible best bounds src weights guard
  let a:=t.fixed n
  let width:=Q*logBudget n h^2
  let machine : OnePass n:=a.run (cap:=t.capacity t.rounds n) G.records.card width inputUnits
  have transfer : (machine.successProbability G (2*t.ε)).toReal=
      ((a.runGuard (cap:=t.capacity t.rounds n) G.records.card inputUnits shapeGuard).successProbability G (2*t.ε)).toReal:=
    congrArg ENNReal.toReal (valid hn h G inputUnits _)
  have bound:= (ideal.trans_eq transfer.symm).trans (success_monotone machine G _ _ accuracy)
  rw [←records_card G]
  change 1-Real.exp (-(L:ℝ))≤(machine.successProbability G (1-(1-1/(b:ℝ))^2)).toReal
  exact bound

theorem weight_accuracy_split (b : ℕ) (hb : 20≤b) :
    let η:=1/(2*(b:ℝ))
    0<η ∧ η≤1/2 ∧ 2*η≤1-(1-1/(b:ℝ))^2 := by
  intro η
  have pos : (0:ℝ)<b:=by exact_mod_cast (show 0<b by omega)
  have le : (1:ℝ)≤b:=by exact_mod_cast (show 1≤b by omega)
  have inv : (1:ℝ)/(b:ℝ)≤1:=(div_le_one pos).mpr le
  have eq : 2*η=1/(b:ℝ):=by dsimp [η];field_simp
  refine ⟨by dsimp [η];positivity,by linarith,?_⟩
  rw [eq]
  nlinarith only [mul_nonneg (div_pos one_pos pos).le (sub_nonneg.mpr inv)]

end MatchingPTAS.CausalCall
