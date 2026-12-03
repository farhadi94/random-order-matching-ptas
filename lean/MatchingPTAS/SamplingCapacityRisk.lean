import MatchingPTAS.SamplingCapacityGroups
import MatchingPTAS.CausalFirstPriceRisk

noncomputable section
namespace MatchingPTAS.CausalCall
open Resources UnknownLength OuterCut PriceRound Acquisition Finset PrefixOrders
open scoped Classical
variable {W m : ℕ} {τ : ℚ}

theorem TuningInput.certified_price_risk (t : TuningInput W τ) (I n x : ℕ)
    (G : GraphInput n) (P : Finset (Edge n)) (unit : Record n→ℕ) (id : Edge n≃Fin m) (w : Edge n→ℕ)
    (weights:∀y∈G.records,unit y=w y.edge) (feasible:Feasible G.edges P)
    (best:∀Q,Feasible G.edges Q→Q.card≤P.card) (vertices:1+(n:ℝ)≤Real.exp x) (rank:(t.rankGate I).value x≤P.card) :
    let a:=t.program I n scoreDen
    let cap:=t.capacity I n
    let c:=a.code (cap:=cap) unit
    let D:=stageMax a.schedule
    ∀(colors : PMF (Vector (Finset (Fin n)) a.B)) (j : Fin a.K),
    ((masterLaw c colors shapeGuard a.schedule G id.toEmbedding D).toOuterMeasure
      (firstFault (t.priceFault I n cap m D G id.toEmbedding w unit P.card) j)).toReal ≤ Real.exp (-(x:ℝ)) := by
  intro a cap c D colors j
  have small:=matching_card_vertices feasible.2
  obtain ⟨o,s,p,eq⟩ : ∃(o:Fin (outerRounds t.gain))(s:Fin (I+1))(p:Test W (τ:ℝ)),j=slotID o s (priceID p):=
    ⟨_,_,_,(slot_reassemble j).symm⟩
  induction s using Fin.cases with
  | zero=>
    have none : firstFault (t.priceFault I n cap m D G id.toEmbedding w unit P.card) j=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr;intro z hz
      have bad:=hz.1;rw [eq,t.outer_fault_empty] at bad;exact bad
    simp [none,Real.exp_nonneg]
  | succ i=>
    rw [eq,←ProgramRecipe.assigned_eq o i p]
    exact first_price_risk t I n cap m x o i p G P w unit id colors shapeGuard (fun _ h=>h) weights feasible best vertices rank
      (fun z _ vis f live good=>t.price_entry_size I n P.card small o i p G unit id.toEmbedding w z colors vis f live good)

end MatchingPTAS.CausalCall
