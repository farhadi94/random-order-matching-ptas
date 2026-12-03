import MatchingPTAS.CausalGroupCensors
import MatchingPTAS.CausalVisitFields

/-! The terminal journal records a subset of the exact eligible input
archive at each price mark. Both censor identities hold at this same visit. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Concentration Finset UnknownLength PriceRound OuterCut Acquisition EndpointSample
open scoped Classical
variable {n cap m D W : ℕ} {τ : ℚ}

set_option maxHeartbeats 1200000 in
theorem TuningInput.visit_mark_subset (t : TuningInput W τ) (I n cap : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) (G : GraphInput n) (unit : Record n→ℕ)
    (id : Edge n↪Fin m) (colors : PMF (Vector (Finset (Fin n)) (t.program I n scoreDen).B)) :
    let a:=t.program I n scoreDen
    let c:=a.code (cap:=cap) unit
    let j:=assigned o i.val I (priceID p)
    let g:=c.group j
    let Y:=t.innerAt I o i
    let den:=fun l=>dyadicCutoff Y.design.par.exponent (Y.design.level n l)
    let N:=Y.design.stages n
    ∀(z : Master n a.K cap a.B m D)(v : GroupVisit G c colors shapeGuard id (a.initialPart g) (a.finalPart g) g Y.rate den N z),
      z.2.current≠none → ∀f,v.start.1.current=some f→
        edgeSet (journalMarks c g z.2)⊆fixedReference c D g.val f id z.1 v.start.2 := by
  intro a c j g Y den N z v live f on
  let pre:=a.initialPart g
  let later:=a.finalPart g
  let phases:=groupStages g den N 0
  let freeze:List (Window a.K×Request):=[(.freeze g N,.boundary)]
  let gain:=gain_choice W t.weight (τ:ℝ) t.time t.grid t.duration
  let mark:=innerMark (t.outerAt I o) t.tolerance t.tolPos (t.innerFactor I o i) gain.choose gain.choose_spec.1 t.time t.duration
  have valid:=requests_valid G c shapeGuard D id z.1 pre _ (initial_ready colors shapeGuard G g.val _ v.init).2 v.start v.previous
  have law:=original_mark_law G c shapeGuard D id z.1 g v.start valid Y.rate ⟨mark.valid.1.le,mark.valid.2.1⟩
    mark.prob mark.atMostOne rfl (tuned_clock t I n cap o i p unit).2.2.1
  have training:=v.training
  rw [trainRequests,requests_append,law,PMF.bind_bind] at training
  obtain ⟨field,_,hit⟩:=(PMF.mem_support_bind_iff _ _ _).mp training
  obtain ⟨y,sample,rest⟩:=(PMF.mem_support_bind_iff _ _ _).mp hit
  have tail : z∈((physicalRequests c shapeGuard D id z.1 ((phases++freeze)++later) y).bind (finishMaster c shapeGuard D id z.1)).support:=by
    simp only [requests_append,PMF.bind_bind]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨v.trained,rest,(PMF.mem_support_bind_iff _ _ _).mpr ⟨v.installed,v.freeze,v.finish⟩⟩
  have quiet : .mark g∉((phases++freeze)++later).map Prod.fst:=by
    simp [phases,freeze,later,stages_unmarked,(a.mark_isolated g).2]
  rw [original_terminal_marker c shapeGuard id z.1 g pre _ (a.mark_isolated g).1 quiet _ G.records (initial_log colors shapeGuard _ v.init)
      v.start y f field v.previous on sample (fun _ _=>rfl) y.1 rfl (fun h=>h) z tail live]
  exact filter_subset _ _

end MatchingPTAS.CausalCall
