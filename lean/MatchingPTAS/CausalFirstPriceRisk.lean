import MatchingPTAS.CausalSparseFreeze
import MatchingPTAS.CausalPriceReplay
import MatchingPTAS.CausalProgramFaults

/-! The chronological first price fault costs exp(-x) on the original
common execution. The deterministic crossing premise concerns prior
slot cardinality only, and is tested at the entry of that same execution. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset OuterCut PriceRound Acquisition Concentration UnknownLength
open scoped Classical
set_option maxHeartbeats 2200000 in
theorem first_price_risk {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap m x : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) (G : GraphInput n) (P : Finset (Edge n))
    (w : Edge n→ℕ) (unit : Record n→ℕ) (id : Edge n≃Fin m) :
    let a:=t.program I n scoreDen
    let j:=assigned o i.val I (priceID p)
    let D:=stageMax a.schedule
    let Y:=t.innerAt I o i
    let N:=Y.design.stages n
    let den:=fun l=>dyadicCutoff Y.design.par.exponent (Y.design.level n l)
    let c:=a.code (cap:=cap) unit
    let g:=c.group j
    let pre:=a.initialPart g
    let late:=a.finalPart g
    let faults:=t.priceFault I n cap m D G id.toEmbedding w unit P.card
    ∀(colors : PMF (Vector (Finset (Fin n)) a.B))(guard : Frame n a.K cap a.B→Bool),
    let law:=masterLaw c colors guard a.schedule G id.toEmbedding D
    (∀f',guard f'=true→shapeGuard f'=true) → (∀v∈G.records,unit v=w v.edge) →
    Feasible G.edges P → (∀Q,Feasible G.edges Q→Q.card≤P.card) →
    1+(n:ℝ)≤Real.exp x → (t.rankGate I).value x≤P.card →
    (∀z∈law.support,∀v : GroupVisit G c colors guard id.toEmbedding pre late g Y.rate den N z,
      ∀f,v.start.1.current=some f → (∀l : Fin a.K,l<j→z∉faults l) →
      ((fixedReference c D g.val f id.toEmbedding z.1 v.start.2).card:ℝ)≤((t.innerFactor I o i+1:ℕ):ℝ)*P.card) →
    (law.toOuterMeasure (firstFault faults j)).toReal≤Real.exp (-(x:ℝ)) := by
  intro a j D Y N den c g pre late faults colors guard law shape weights feasible best logn rank size
  let rest:=trainRequests g Y.rate den N++[(.freeze g N,.boundary)]++late
  have schedule : a.schedule=pre++rest:=(tuned_clock t I n cap o i p unit).2.1
  let E:=firstFault faults j
  have cold:=grouped_cold (cap:=cap) a unit j
  change ((masterLaw c colors guard a.schedule G id.toEmbedding D).toOuterMeasure E).toReal≤_
  rw [schedule]
  apply master_risk c colors guard pre rest G id.toEmbedding D j cold E _ (Real.exp_pos _).le
  intro h entered tab fields s past valid blank
  let col:=dates D m (c.prefixRates j)
  let finish:=fun u=>let v:=patchField tab j u
    (physicalRequests c guard D id.toEmbedding v rest s).bind (finishMaster c guard D id.toEmbedding v)
  let κ:=col.bind finish
  change (κ.toOuterMeasure E).toReal≤_
  by_cases witness : ∃z∈κ.support,z∈E
  · obtain ⟨z,support,failed⟩:=witness
    obtain ⟨u,hu,last⟩:=(PMF.mem_support_bind_iff _ _ _).mp support
    obtain ⟨native,table,v,same⟩:=bridge_cut G c colors guard id.toEmbedding j pre late g Y.rate den N tab u h s z cold entered fields past hu last
    have actual : z∈law.support:=by change z∈(masterLaw c colors guard a.schedule G id.toEmbedding D).support;rw [schedule];exact native
    have absent : .mark g∉pre.map Prod.fst:=fun here=>by
      have cmp:=a.earlier_owner g (.mark g) here;exact (Nat.lt_irrefl _) cmp
    have snapshot:=v.certificate G c colors guard id.toEmbedding pre late g j Y.rate den N z (a.recipes j) w absent
    rw [same] at snapshot
    have fault : z∈faults j:=failed.1
    have which:=t.price_fault_at I n cap m D G id.toEmbedding w unit P.card o i p
    change z∈t.priceFault I n cap m D G id.toEmbedding w unit P.card j at fault
    rw [which] at fault
    obtain ⟨cert,built,_⟩:=fault
    cases state : s.1.current with
    | none=>rw [snapshot,state] at built;contradiction
    | some f=>
      have small:=size z actual v f (same ▸ state) failed.2
      have gj : g.val≤j.val:=Nat.div_mul_le_self j.val (priceSlots W τ)
      have eq:=fixed_only_old c D g.val f id.toEmbedding z.1 tab s.2 (a.causal_candidates unit f.colors)
        (fun e l lt=>by
          have ne : l≠j:=fun eq=>by subst l;omega
          simp [table,patchField,transposeTable,Function.update_of_ne ne])
      rw [same,eq] at small
      have bad:=sparse_freeze t I n cap m x o i p G P w unit f guard id tab colors h s shape weights entered past state valid blank feasible best small logn rank
      have sub : E⊆faults j:=fun _ hit=>hit.1
      have cost:=κ.toOuterMeasure.mono sub
      change κ.toOuterMeasure E≤κ.toOuterMeasure (t.priceFault I n cap m D G id.toEmbedding w unit P.card (assigned o i.val I (priceID p))) at cost
      rw [which] at cost
      exact (ENNReal.toReal_mono (by rw [PMF.toOuterMeasure_apply];exact κ.tsum_coe_indicator_ne_top _) cost).trans bad
  · have none : κ.toOuterMeasure E=0:=(κ.toOuterMeasure_apply_eq_zero_iff _).mpr
        (Set.disjoint_left.mpr fun z hz hit=>witness ⟨z,hz,hit⟩)
    rw [none,ENNReal.toReal_zero];exact (Real.exp_pos _).le

end MatchingPTAS.CausalCall
