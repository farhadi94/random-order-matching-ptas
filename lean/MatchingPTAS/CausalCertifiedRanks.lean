import MatchingPTAS.CausalActualSlotRank
import MatchingPTAS.SamplingCapacityEOF
import MatchingPTAS.CausalFixedProgram

/-! Every numbered slot simultaneously obtains its terminal edge count
and physical matching on precisely the event used in the confidence
argument. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset UnknownLength OuterCut PriceRound Acquisition Concentration
open scoped Classical
theorem TuningInput.certified_ranks {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (n m : ℕ) (G : GraphInput n)
    (id : Edge n↪Fin m) (w : Edge n→ℕ) (unit : Record n→ℕ) (P : Finset (Edge n)) (feas : Feasible G.edges P)
    (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W) (orig : ∀e∈G.edges,G.w e=(w e:ℚ))
    (weights : ∀x∈G.records,unit x=w x.edge) :
    let I:=t.rounds
    let a:=t.fixed n
    let D:=stageMax a.schedule
    let cap:=t.capacity I n
    let c:=a.code (cap:=cap) unit
    let colors:=physicalColors n a.seedTime
    let law:=masterLaw c colors shapeGuard a.schedule G id D
    let early:=t.priceFault I n cap m D G id w unit P.card
    ∀z∈law.support,let u:=fullSample c a.obs G P.card z.2
      (∀j,z∉early j) → ∃f,z.2.current=some f ∧
        ∀(o : Fin (outerRounds t.gain))(i : Fin I)(q : Test W (τ:ℝ)),
          let j:=assigned o i.val I (priceID q)
          (slotEdges f.boxes j).card≤(t.innerAt I o i).archive*P.card ∧
          slotRank (u.series (D:=priceSlots W τ) w bounds o.val) t.weight (τ:ℝ) (1/33) u.scale t.priceTime i.val q j := by
  intro I a D cap c colors law early z supported u clean
  obtain ⟨f,reached,_⟩:=t.certified_final I n P.card (matching_card_vertices feas.2) G unit id w z colors supported clean
  have ⟨live,same,_⟩:=master_live_frame c colors D id G a.schedule a.obs P.card z supported f reached
  refine ⟨f,reached,?_⟩
  intro o i q j
  have paid:=actual_slot_rank t I n cap m D P.card o i q G unit w bounds orig weights id colors z supported live (clean j)
  exact ⟨same ▸ paid.2,paid.1⟩

end MatchingPTAS.CausalCall
