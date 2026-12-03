import MatchingPTAS.CausalCertifiedRanks
import MatchingPTAS.CausalMasterConfidence
import MatchingPTAS.SamplingCapacityRisk
import MatchingPTAS.CausalConfiguredAccuracy

/-! The configured one-pass algorithm returns original edges of a feasible
matching on every execution. Under a uniformly random order it attains the
requested approximation with the requested confidence on every input. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength WeightBlocks OuterCut PriceRound
open scoped Classical

theorem large_rank_accuracy (η : ℝ) (pos : 0<η) (small : η≤1/2) (W : ℕ) (hW : 0<W) :
    ∃(τ : ℚ)(t : TuningInput W τ),t.ε=η ∧
      ∀(n level : ℕ),0<n→∀(G : GraphInput n)(P : Finset (Edge n))(w : Edge n→ℕ),
      Feasible G.edges P→(∀Q,Feasible G.edges Q→Q.card≤P.card)→
      (∀e∈G.edges,1≤w e ∧ w e≤W)→(∀e∈G.edges,G.w e=(w e:ℚ))→(∀v∈G.records,inputUnits v=w v.edge)→
      (t.rankGate t.rounds).value (riskLog level n (t.errorCount t.rounds))≤P.card →
      1-Real.exp (-(level:ℝ))≤(((t.fixed n).runGuard (cap:=t.capacity t.rounds n) G.records.card inputUnits shapeGuard).successProbability G (2*t.ε)).toReal := by
  obtain ⟨τ,t,precision,duration,decoder⟩:=fixed_program_guard η pos small W hW
  refine ⟨τ,t,precision,?_⟩
  intro n level hn G P w feas best bounds orig weights gate
  let I:=t.rounds
  let a:=t.fixed n
  let D:=stageMax a.schedule
  let cap:=t.capacity I n
  let m:=Fintype.card (Edge n)
  let id:=Fintype.equivFin (Edge n)
  let c:=a.code (n:=n) (cap:=cap) inputUnits
  let colors:=physicalColors n a.seedTime
  let p:=masterLaw c colors shapeGuard a.schedule G id.toEmbedding D
  let read:=fun z:Master n a.K cap a.B m D=>fullSample c a.obs G P.card z.2
  let faults:=t.faults n cap m G id.toEmbedding w inputUnits P.card
  let x:=riskLog level n (t.errorCount I)
  have prices:=t.certified_price_risk I n x G P inputUnits id w weights feas best (t.fault_budget I n level).1 gate colors
  obtain ⟨δ,sum,risks⟩:=t.master_confidence n cap m level G id.toEmbedding w inputUnits P feas best bounds (duration n) gate prices
  have law : p.map read=a.lawGuard inputUnits shapeGuard G P.card:=
    master_projection c colors shapeGuard a.schedule G id.toEmbedding a.obs P.card
  have dec:=decoder G w bounds orig inputUnits weights shapeGuard P.card p read faults δ law
    (fun z hz clean=>by
      have slots:=t.certified_ranks n m G id.toEmbedding w inputUnits P feas bounds orig weights z hz
      have good:=t.master_clean n cap m G id.toEmbedding w inputUnits P feas best bounds z hz slots clean
      simpa only [precision] using good) risks
  rw [precision]
  exact (sub_le_sub_left sum 1).trans dec

theorem all_graph_accuracy (ε : ℝ) (positive : 0<ε) :
    let b:=max 20 ⌈11/ε⌉₊
    ∃(τ : ℚ)(t : TuningInput (b^b) τ)(Q sRadius eRadius : ℕ)(C : ℝ)(E : ℕ),0<C ∧
      ∀(n B : ℕ),0<n→∀δ : ℝ,0<δ→δ≤1→
      let h:=confidenceBits δ
      let T:=publicThreshold t t.rounds n h b (t.errorCount t.rounds)
      let A:=wrapped (le_max_left 20 ⌈11/ε⌉₊) n T sRadius eRadius h
        (fun N=>t.labeled t.rounds n h Q N inputUnits)
      (∃bits : ℕ,(bits:ℝ)≤C*n*streamLog n δ^E*(B+streamLog n δ) ∧
        Nonempty (InputStates A B (n*n) ↪ Fin (2^bits))) ∧
      ∀G : GraphInput n,(∀M∈(A.output G).support,Feasible G.edges M) ∧
        1-δ≤(A.successProbability G ε).toReal := by
  intro b
  have hb : 20≤b:=le_max_left _ _
  have hW : 0<b^b:=pow_pos (by omega) _
  let η:=1/(2*(b:ℝ))
  obtain ⟨pos,small,split⟩:=weight_accuracy_split b hb
  obtain ⟨τ,t,precision,known⟩:=large_rank_accuracy η pos small (b^b) hW
  exact ⟨τ,t,configured_accuracy ε positive t (by rw [precision];exact split) known⟩

end MatchingPTAS.CausalCall
