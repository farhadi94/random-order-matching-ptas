import MatchingPTAS.CausalTunedClock
import MatchingPTAS.CausalConditionalFreeze
import MatchingPTAS.CausalCurrentSources
import MatchingPTAS.CausalIdleScratch

/-! On any attained live incoming state with a sufficiently sparse
previous subgraph, failure of this physical slot costs exp(-x).
The input weight, graph, rank and data-dependent older votes are fixed
throughout its complete actual-stream comparison. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver Acquisition Concentration LocalPatterns PriceRound OuterCut UnknownLength EndpointSample
open scoped Classical NNReal
set_option maxHeartbeats 2200000 in
theorem sparse_freeze {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap m x : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) :
    let a:=t.program I n scoreDen
    let j:=assigned o i.val I (priceID p)
    let D:=stageMax a.schedule
    let Y:=t.innerAt I o i
    let N:=Y.design.stages n
    ∀(G : GraphInput n)(P : Finset (Edge n))(w : Edge n→ℕ)(unit : Record n→ℕ)(f : Frame n a.K cap a.B)
      (guard : Frame n a.K cap a.B→Bool)(id : Edge n≃Fin m)(tab : Fin m→EdgeTicket a.K D)
      (colors : PMF (Vector (Finset (Fin n)) a.B))(h : FullHistory n a.K cap a.B)(s : Position n a.K cap a.B),
    let c:=a.code (cap:=cap) unit
    let g:=c.group j
    let col:=dates D m (c.prefixRates j)
    let K:=fixedReference c D g.val f id.toEmbedding tab s.2
    let E:=freezeFault G c id.toEmbedding g j N (a.recipes j) w P.card (Y.archive*P.card) Y.slack
    let remaining:=trainRequests g Y.rate (fun l=>dyadicCutoff Y.design.par.exponent (Y.design.level n l)) N++
      [(.freeze g N,.boundary)]++a.finalPart g
    (∀f',guard f'=true→shapeGuard f'=true) → (∀v∈G.records,unit v=w v.edge) →
    h∈(tracedStart colors guard).support →
    s∈(physicalRequests c guard D id.toEmbedding tab (a.initialPart g) (h,G.records)).support →
    s.1.current=some f → consumed G s → blank j.val s.1 →
    Feasible G.edges P → (∀Q,Feasible G.edges Q→Q.card≤P.card) →
    (K.card:ℝ)≤((t.innerFactor I o i+1:ℕ):ℝ)*P.card →
    1+(n:ℝ)≤Real.exp x → (t.rankGate I).value x≤P.card →
    ((col.bind (fun u=>let table:=patchField tab j u
       (physicalRequests c guard D id.toEmbedding table remaining s).bind (finishMaster c guard D id.toEmbedding table))).toOuterMeasure E).toReal≤
       Real.exp (-(x:ℝ)) := by
  intro a j D Y N G P w unit f guard id tab colors h s c g col K E remaining health weight start prior live valid blank feasible best sparse logn rank
  let F:=t.innerFactor I o i
  let gain:=gain_choice W t.weight (τ:ℝ) t.time t.grid t.duration
  let marker:=innerMark (t.outerAt I o) t.tolerance t.tolPos F gain.choose gain.choose_spec.1 t.time t.duration
  have small : marker.prob<1:=by
    have near:=marker.valid.2.2.1.trans (min_le_right _ _)
    have tiny : (gain.choose:ℝ)≤(1:ℝ)/16:=by
      exact (Rat.cast_le.mpr gain.choose_spec.2.1).trans_eq (by norm_num)
    change (marker.rate:ℝ)<1;linarith only [near,tiny]
  have kit:=tuned_clock t I n cap o i p unit
  obtain ⟨owner,calendar,rho,large,rates,nonneg,leD,cumul⟩:=kit
  have earlier : ∀w∈(a.initialPart g).map Prod.fst,groupOfWindow w≠g:=by
    intro v hv eq;have lt:=a.earlier_owner g v hv;rw [eq] at lt;omega
  have noMark : .mark g∉(a.initialPart g).map Prod.fst:=fun hx=>earlier _ hx rfl
  have fresh:=ready_scratch c colors guard D id.toEmbedding tab j (a.initialPart g) earlier h start G s prior f live
  let J:=edgeSet (s.2.filter (fun y=>c.candidate f.colors j (promisedVotes c f D id.toEmbedding tab y) y))
  have src:=a.price_sources G unit s valid f live o i p id.toEmbedding tab
  have apart : Disjoint K J:=src.2.2.1
  let e:=Labels.fromSets K J apart id.toEmbedding
  let recipe:=a.recipes j
  let old:=clear f.censors[recipe.oldCensor.val] (fixedReference c D recipe.oldStart f id.toEmbedding tab s.2)
  let rule:=frozenAnswer recipe w (markSide f.colors recipe.cut) (recipe.seedBits.map (markSide f.colors)) old
  have sub : e.J⊆G.edges:=by
    rw [show e.J=J from Labels.candidate_labels K J apart id.toEmbedding,←edgeSet_records G]
    exact Finset.image_subset_image src.2.1
  have gridPos : (0:ℚ)<τ:=by exact_mod_cast t.grid
  have common : 0<recipe.common:=(installed_grid (a.baseTest j) W _ τ _ t.weight gridPos).1
  have zero (v) : rule v ∅=1:=frozen_isolate recipe w old unit f.colors f.censors f.boxes common gridPos.le v
  have lim:=t.inner_design_risk I o i x e G.edges P feasible best sub sparse logn rank (fun _=>rule)
    (fun _ v Q=>frozen_binary recipe w _ _ old v Q) (fun _ v=>zero v)
  have call:=conditional_freeze t I n cap m D P.card o i p G w unit f guard id tab h s apart (a.initialPart g) (a.finalPart g)
    Y.rate ⟨marker.valid.1.le,marker.valid.2.1⟩ marker.prob marker.positive small rfl ((F+1:ℕ):ℝ) Y.slack
    (initial_log colors guard h start) noMark prior health weight valid blank live fresh rho large rates nonneg leD cumul
  have bound:=call.trans lim
  simp only [remaining,requests_append,PMF.bind_bind]
  exact bound

end MatchingPTAS.CausalCall
