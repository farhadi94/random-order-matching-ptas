import MatchingPTAS.CausalRoundSoundness
import MatchingPTAS.CausalPriorSize
import MatchingPTAS.CausalEmptyActualSlot

/-! The chronological archive errors and terminal numerical errors use
one public confidence level. A run which passes the archive tests has
only to supply its surviving frame and the certified size and rank of each
box to meet the hypotheses of the fixed-program decoder. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength PriceRound OuterCut CausalCommandPlan
open scoped Classical
variable {W : ℕ} {τ : ℚ}

def TuningInput.faults (t : TuningInput W τ) (n cap m : ℕ) (G : GraphInput n)
    (id : Edge n↪Fin m) (w : Edge n→ℕ) (unit : Record n→ℕ) (r : ℕ) :=
  let a:=t.fixed n
  let D:=stageMax a.schedule
  let v:=Fintype.equivFin (RoundFault (outerRounds t.gain) t.rounds)
  orderedFailures (t.priceFault t.rounds n cap m D G id w unit r)
    (fun j=>t.roundFault n cap m G w unit r (v.symm j))

set_option maxHeartbeats 1800000 in
theorem TuningInput.master_confidence (t : TuningInput W τ) (n cap m level : ℕ) (G : GraphInput n)
    (id : Edge n↪Fin m) (w : Edge n→ℕ) (unit : Record n→ℕ) (P : Finset (Edge n))
    (feas : Feasible G.edges P) (best : ∀Q,Feasible G.edges Q→Q.card≤P.card)
    (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W) (short : 8*W*cost (t.fixed n).schedule≤(τ:ℝ)) :
    let I:=t.rounds
    let a:=t.fixed n
    let D:=stageMax a.schedule
    let c:=a.code (cap:=cap) unit
    let p:=masterLaw c (physicalColors n a.seedTime) shapeGuard a.schedule G id D
    let x:=riskLog level n (t.errorCount I)
    let faults:=t.faults n cap m G id w unit P.card
    (t.rankGate I).value x≤P.card →
    (∀j,(p.toOuterMeasure (firstFault (t.priceFault I n cap m D G id w unit P.card) j)).toReal≤Real.exp (-(x:ℝ))) →
    ∃δ : Fin (a.K+Fintype.card (RoundFault (outerRounds t.gain) I)) → ℝ, (∑i,δ i)≤Real.exp (-(level:ℝ)) ∧ ∀i,(p.toOuterMeasure (firstFault faults i)).toReal≤δ i := by
  intro I a D c p x faults gate price
  let O:=outerRounds t.gain
  let K:=a.K
  let L:=Fintype.card (RoundFault O I)
  let v:=Fintype.equivFin (RoundFault O I)
  let early:=t.priceFault I n cap m D G id w unit P.card
  let late:=fun j:Fin L=>t.roundFault n cap m G w unit P.card (v.symm j)
  let b:=fun j:Fin L=>(roundCost (fun o=>(t.outerAt I o).seedTime) (v.symm j):ℝ)
  let d:=fun j:Fin (K+L)=>Fin.addCases (fun _:Fin K=>(1:ℝ)) b j*Real.exp (-(x:ℝ))
  obtain ⟨logn,sum⟩:=t.fault_budget I n level
  refine ⟨d,sum,?_⟩
  have risk (j:Fin L) : (p.toOuterMeasure (lateFailure early (late j))).toReal≤b j*Real.exp (-(x:ℝ)):=by
    have mono : p.toOuterMeasure (lateFailure early (late j))≤p.toOuterMeasure (late j):=p.toOuterMeasure.mono (fun _ h=>h.1)
    have finite : p.toOuterMeasure (late j)≠⊤:=by rw [PMF.toOuterMeasure_apply];exact p.tsum_coe_indicator_ne_top _
    exact (ENNReal.toReal_mono finite mono).trans (t.round_fault_risk n cap m G w unit id P feas best bounds x logn gate short (v.symm j))
  have all:=ordered_risk p early late (fun _=>Real.exp (-(x:ℝ))) (fun j=>b j*Real.exp (-(x:ℝ))) price risk
  intro j
  change (p.toOuterMeasure (firstFault (orderedFailures early late) j)).toReal≤d j
  have costEq (i:Fin (K+L)) : Fin.addCases (fun _:Fin K=>Real.exp (-(x:ℝ))) (fun v=>b v*Real.exp (-(x:ℝ))) i=d i:=by
    refine Fin.addCases ?_ ?_ i
    · intro h;simp only [d,Fin.addCases_left,one_mul]
    · intro h;simp only [d,Fin.addCases_right]
  exact (all j).trans_eq (costEq j)

set_option maxHeartbeats 1400000 in
theorem TuningInput.master_clean (t : TuningInput W τ) (n cap m : ℕ) (G : GraphInput n)
    (id : Edge n↪Fin m) (w : Edge n→ℕ) (unit : Record n→ℕ) (P : Finset (Edge n))
    (feas : Feasible G.edges P) (best : ∀Q,Feasible G.edges Q→Q.card≤P.card)
    (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W) :
    let I:=t.rounds
    let a:=t.fixed n
    let D:=stageMax a.schedule
    let c:=a.code (cap:=cap) unit
    let p:=masterLaw c (physicalColors n a.seedTime) shapeGuard a.schedule G id D
    let early:=t.priceFault I n cap m D G id w unit P.card
    let M:=optimumMatching G.edges (fun e=>(w e:ℚ))
    ∀z∈p.support,let u:=fullSample c a.obs G P.card z.2
      ( (∀j,z∉early j) → ∃f,z.2.current=some f ∧
        ∀(o : Fin (outerRounds t.gain))(i : Fin I)(q : Test W (τ:ℝ)),
          let j:=assigned o i.val I (priceID q)
          (slotEdges f.boxes j).card≤(t.innerAt I o i).archive*P.card ∧
          slotRank (u.series (D:=priceSlots W τ) w bounds o.val) t.weight (τ:ℝ) (1/33) u.scale t.priceTime i.val q j) →
      (∀j,z∉t.faults n cap m G id w unit P.card j) →
      ∀j,u∉physicalFailure G w bounds M t.ε t.gain (τ:ℝ) (1/33) (t.moment (failureOuter j))
        (t.tolerance (t.moment (failureOuter j))) t.weight t.priceTime priceID j := by
  intro I a D c p early M z hz u slots clean
  let v:=Fintype.equivFin (RoundFault (outerRounds t.gain) I)
  obtain ⟨prior,late⟩:=ordered_clear early (fun j=>t.roundFault n cap m G w unit P.card (v.symm j)) z clean
  obtain ⟨f,live,info⟩:=slots prior
  have clear (j) : z∉t.roundFault n cap m G w unit P.card j:=by
    have hj:=late (v j)
    rwa [v.symm_apply_apply] at hj
  have thin (o : Fin (outerRounds t.gain)) (s : Fin (I+1)) :
      (prefixGraph f.boxes (epoch o s*priceSlots W τ)).card≤t.innerFactor I o (s.val-1)*P.card:=by
    apply t.archive_so_far I n P.card cap f.boxes o s
    · intro v j _
      have empty:=a.outer_slot_empty unit v j G shapeGuard (physicalColors n a.seedTime) id z f live hz
      simp [slotEdges,empty,edgeSet]
    · intro v i j _
      let q:Test W (τ:ℝ):=finProdFinEquiv.symm j
      have eq : priceID q=j:=Equiv.apply_symm_apply _ _
      have size:=(info v i q).1
      rwa [ProgramRecipe.assigned_eq,eq] at size
  obtain ⟨alive,num⟩:=t.sound_rounds n cap m G w bounds unit id P feas best z hz f live thin clear
  intro j
  rcases j with _|o|o|⟨o,i,q⟩
  · simpa only [physicalFailure,Set.mem_setOf_eq,Bool.not_eq_true] using alive
  · exact fun fail=>fail.2 (num o).1
  · exact fun fail=>fail.2 (num o).2
  · exact fun fail=>fail.2 (info o i q).2

end MatchingPTAS.CausalCall
