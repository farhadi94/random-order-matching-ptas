import MatchingPTAS.CausalFirstPriceRisk

/-! One simultaneous chronological confidence budget includes every
actual controller slot, with zero risk in the outer marking-only blocks. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset OuterCut PriceRound Acquisition Concentration UnknownLength
open scoped Classical
set_option maxHeartbeats 1100000 in
theorem all_price_risks {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap m x : ℕ) (G : GraphInput n)
    (P : Finset (Edge n)) (w : Edge n→ℕ) (unit : Record n→ℕ) (id : Edge n≃Fin m) :
    let a:=t.program I n scoreDen
    let D:=stageMax a.schedule
    let c:=a.code (cap:=cap) unit
    let faults:=t.priceFault I n cap m D G id.toEmbedding w unit P.card
    ∀(colors : PMF (Vector (Finset (Fin n)) a.B))(guard : Frame n a.K cap a.B→Bool),
    let law:=masterLaw c colors guard a.schedule G id.toEmbedding D
    (∀f,guard f=true→shapeGuard f=true) → (∀v∈G.records,unit v=w v.edge) →
    Feasible G.edges P → (∀Q,Feasible G.edges Q→Q.card≤P.card) →
    1+(n:ℝ)≤Real.exp x → (t.rankGate I).value x≤P.card →
    (∀(o : Fin (outerRounds t.gain))(i : Fin I)(p : Test W (τ:ℝ)),
      let j:=assigned o i.val I (priceID p)
      let g:=c.group j
      let Y:=t.innerAt I o i
      let den:=fun l=>dyadicCutoff Y.design.par.exponent (Y.design.level n l)
      ∀z∈law.support,∀v : GroupVisit G c colors guard id.toEmbedding (a.initialPart g) (a.finalPart g) g Y.rate den (Y.design.stages n) z,
        ∀f,v.start.1.current=some f → (∀l : Fin a.K,l<j→z∉faults l) →
        ((fixedReference c D g.val f id.toEmbedding z.1 v.start.2).card:ℝ)≤((t.innerFactor I o i+1:ℕ):ℝ)*P.card) →
    ∀j : Fin a.K,(law.toOuterMeasure (firstFault faults j)).toReal≤Real.exp (-(x:ℝ)) := by
  intro a D c faults colors guard law shape weights good best logn rank size j
  obtain ⟨o,time,p,h⟩ : ∃(o : Fin (outerRounds t.gain))(s : Fin (I+1))(p : Test W (τ:ℝ)),slotID o s (priceID p)=j:=
    ⟨(coords j).1,(coords j).2.1,(coords j).2.2,slot_reassemble j⟩
  subst j
  refine Fin.cases ?_ (fun i=>?_) time
  · have empty : faults (slotID o (0:Fin (I+1)) (priceID p))=∅:=t.outer_fault_empty I n cap m D G id.toEmbedding w unit P.card o p
    have nil : firstFault faults (slotID o (0:Fin (I+1)) (priceID p))=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz;have bad:=hz.1;rw [empty] at bad;exact bad
    rw [nil];simp [Real.exp_nonneg]
  · rw [←ProgramRecipe.assigned_eq o i p]
    exact first_price_risk t I n cap m x o i p G P w unit id colors guard shape weights good best logn rank (size o i p)

end MatchingPTAS.CausalCall
