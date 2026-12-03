import MatchingPTAS.CausalCompletedCensor
import MatchingPTAS.CausalPriceVisit
import MatchingPTAS.CausalNumericalMarks

/-! At the start and freeze of an actual numbered test its old and new
endpoint censors are exactly the two marks read from the terminal journal. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Concentration Finset EndpointSample CausalCommandPlan OuterCut PriceRound Acquisition UnknownLength
open scoped Classical NNReal
variable {O I W n m D cap : ℕ} {τ : ℚ}

theorem ProgramRecipe.old_in_price_prefix (a : ProgramRecipe O I W τ) (o : Fin O) (i : Fin I) :
    let g:=ProgramRecipe.first (W:=W) (τ:=τ) o i.succ
    let old:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
    .mark old∈(a.initialPart g).map Prod.fst := by
  intro g old
  let d:=priceSlots W τ
  have pos : 0<d:=Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have before : old.val<g.val:=(period_order pos o i ⟨0,pos⟩).1
  have member : old∈(List.finRange a.K).take g.val:=by
    apply List.mem_iff_getElem.mpr
    refine ⟨old.val,by simpa only [List.length_take,List.length_finRange,Nat.min_eq_left g.isLt.le] using before,?_⟩
    simp
  dsimp only [initialPart]
  rw [List.map_flatMap]
  apply List.mem_flatMap.mpr
  refine ⟨old,member,?_⟩
  rw [group_projection,show groupWindows I d (fun j=>(a.spec j).stages) old=[.mark old] from scheduled_outer pos o _]
  simp

set_option maxHeartbeats 1100000 in
theorem TuningInput.visit_censors (t : TuningInput W τ) (I n cap : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) (G : GraphInput n) (unit : Record n→ℕ)
    (id : Edge n↪Fin m) (colors : PMF (Vector (Finset (Fin n)) (t.program I n scoreDen).B)) :
    let a:=t.program I n scoreDen
    let c:=a.code (cap:=cap) unit
    let j:=assigned o i.val I (priceID p)
    let g:=c.group j
    let old:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
    let Y:=t.innerAt I o i
    let den:=fun l=>dyadicCutoff Y.design.par.exponent (Y.design.level n l)
    let N:=Y.design.stages n
    ∀(z : Master n a.K cap a.B m D)(v : GroupVisit G c colors shapeGuard id (a.initialPart g) (a.finalPart g) g Y.rate den N z),
      ∀entry installed,v.start.1.current=some entry→v.installed.1.current=some installed→
      entry.censors[old.val]=coveredVertices (edgeSet (journalMarks c old z.2)) ∧
      installed.censors[g.val]=coveredVertices (edgeSet (journalMarks c g z.2)) := by
  intro a c j g old Y den N z v entry installed start event
  let pre:=a.initialPart g
  let later:=a.finalPart g
  let train:=trainRequests g Y.rate den N
  let freeze:List (Window a.K×Request):=[(.freeze g N,.boundary)]
  have params:=tuned_clock t I n cap o i p unit
  have own : g=ProgramRecipe.first o i.succ:=params.1
  have schedule : a.schedule=pre++((train++freeze)++later):=params.2.1
  have tail : z∈((physicalRequests c shapeGuard D id z.1 ((train++freeze)++later) v.start).bind (finishMaster c shapeGuard D id z.1)).support:=by
    simp only [requests_append,PMF.bind_bind]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨v.trained,v.training,(PMF.mem_support_bind_iff _ _ _).mpr ⟨v.installed,v.freeze,v.finish⟩⟩
  have through : v.installed∈(physicalRequests c shapeGuard D id z.1 ((pre++train)++freeze) (v.initial,G.records)).support:=by
    simp only [requests_append,PMF.bind_bind]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨v.start,v.previous,(PMF.mem_support_bind_iff _ _ _).mpr ⟨v.trained,v.training,v.freeze⟩⟩
  let mark:=outerMark t.ε t.positive W t.weight (t.outerFactor I o) t.time t.duration
  have q : (a.spec old).initial=mark.rate:=by rw [a.first_spec];rfl
  let gain:=gain_choice W t.weight (τ:ℝ) t.time t.grid t.duration
  let inner:=innerMark (t.outerAt I o) t.tolerance t.tolPos (t.innerFactor I o i) gain.choose gain.choose_spec.1 t.time t.duration
  have innerQ : (a.spec g).initial=Y.rate:=by rw [own,a.first_spec,t.inner_geometry];rfl
  constructor
  · apply completed_censor G c colors D id z.1 old (a.spec old).initial (q ▸ ⟨mark.valid.1.le,mark.valid.2.1⟩) mark.prob mark.atMostOne
      (congrArg (fun v:ℚ=>(v:ℝ)) q) rfl (fun _ _=>rfl) (a.initialPart old) pre _ (a.finalPart old) _
      (a.mark_isolated old).1 (a.mark_isolated old).2 (schedule.symm.trans (a.outer_marker_schedule o)) v.initial v.init v.start v.previous entry start z tail
    change .mark old∈(a.initialPart g).map Prod.fst
    rw [own];exact a.old_in_price_prefix o i
  · have used : .mark g∈((pre++train)++freeze).map Prod.fst:=by simp [train,trainRequests]
    have quiet:=a.inner_marker_schedule o i
    have ds : ((pre++train)++freeze)++later=(a.initialPart g++[(.mark g,.random (a.spec g).initial)])++a.afterInnerMark g:=by
      calc
        _ = a.schedule:=by simpa only [List.append_assoc] using schedule.symm
        _ = _:=by rw [own];exact quiet.1
    apply completed_censor G c colors D id z.1 g (a.spec g).initial (innerQ ▸ ⟨inner.valid.1.le,inner.valid.2.1⟩) inner.prob inner.atMostOne
      (congrArg (fun v:ℚ=>(v:ℝ)) innerQ) rfl (fun _ _=>rfl) pre _ later (a.afterInnerMark g) used (a.mark_isolated g).1
      (by rw [own];exact quiet.2) ds v.initial v.init v.installed through installed event z v.finish

end MatchingPTAS.CausalCall
