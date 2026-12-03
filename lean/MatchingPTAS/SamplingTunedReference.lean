import MatchingPTAS.SamplingTraceReference
import MatchingPTAS.SamplingTunedIncrement

/-! The genuine price callback for a numbered stage is exact on the
observations from its own physical reference interval. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver Acquisition Concentration LocalPatterns PriceRound OuterCut UnknownLength

set_option maxHeartbeats 1400000 in
theorem tuned_tag_score {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) :
    let a:=t.program I n scoreDen
    let j:=assigned o i.val I (priceID p)
    let recipe:=a.recipes j
    let Y:=t.innerAt I o i
    let g:=Y.design
    ∀(G : GraphInput n)(w : Edge n→ℕ)(unit : Record n→ℕ)(f : Frame n a.K cap a.B)
      (vote : Record n→Vector Bool a.K)(s : StageRecords n)(later : List (Record n))(l : ℕ),l<g.stages n →
    let c:=a.code (cap:=cap) unit
    let prev:=clear f.censors[recipe.oldCensor.val]
      (edgeSet (CausalCall.tagged f.boxes vote recipe.oldStart (s.first++later).toFinset))
    let rule:=frozenAnswer recipe w (markSide f.colors recipe.cut) (recipe.seedBits.map (markSide f.colors)) prev
    let cfg:=trainingConfig g.par Y.radius Y.degree rule (g.level n) (g.size n) (g.degree n)
    fits (votesOf vote) (bankOf f.boxes) s.first →
    (∀x∈s.first,x∉sourceRows f.boxes) → (∀x∈later,x∉sourceRows f.boxes ∧ x∉s.first) →
    (∀x∈sourceRows f.boxes,x∈G.records) → (∀x∈s.first++later,x∈G.records) →
    (∀x∈G.records,unit x=w x.edge) →
    (s.observed c j f vote).toFinset⊆CausalCall.tagged f.boxes vote (c.group j).val s.first.toFinset →
    c.degreeLimit j l=cfg.degreeLimit l ∧
      ∀v,c.score f.colors f.censors (advance f.boxes vote s.first) j l (s.observed c j f vote) v=
       cfg.size l*refEstimate cfg l (s.batch c j f vote).reference v := by
  intro a j recipe Y g G w unit f vote s later l active c prev rule cfg fitsOld newRows unread held physical units oldTags
  let rows:=s.observed c j f vote
  let d:=(c.group j).val
  let K:=(1+2*Y.degree)^Y.radius*Y.degree
  have radius : acquisitionRadius recipe=Y.radius:=t.price_radius I n scoreDen o i p
  have denom : 0<recipe.common:=by
    change 0<(_ : ℚ).den*(_ : ℚ).den*(_ : ℚ).den
    positivity
  have ident:=tuned_increment t I n cap o i p unit f.colors f.censors (advance f.boxes vote s.first) rows rule l active
  constructor
  · exact ident.1
  · intro v
    apply ident.2 v
    have known:=score_after_reference recipe G w unit f.boxes vote d s.first later rows f.colors f.censors
      denom g.par.polynomial K v fitsOld newRows unread held physical units oldTags
    intro S sub
    change rootedSquare g.par.polynomial Y.radius K rule v S=_
    exact (congrArg (fun R=>rootedSquare g.par.polynomial R K rule v S) radius.symm).trans (known S sub)

set_option maxHeartbeats 1400000 in
theorem tuned_observed_score {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) :
    let a:=t.program I n scoreDen
    let j:=assigned o i.val I (priceID p)
    let recipe:=a.recipes j
    let Y:=t.innerAt I o i
    let g:=Y.design
    ∀(G : GraphInput n)(w : Edge n→ℕ)(unit : Record n→ℕ)(f : Frame n a.K cap a.B)
      (vote : Record n→Vector Bool a.K)(s : StageRecords n)(later : List (Record n))(l : ℕ),l<g.stages n →
    let c:=a.code (cap:=cap) unit
    let prev:=clear f.censors[recipe.oldCensor.val]
      (edgeSet (CausalCall.tagged f.boxes vote recipe.oldStart (s.first++later).toFinset))
    let rule:=frozenAnswer recipe w (markSide f.colors recipe.cut) (recipe.seedBits.map (markSide f.colors)) prev
    let cfg:=trainingConfig g.par Y.radius Y.degree rule (g.level n) (g.size n) (g.degree n)
    fits (votesOf vote) (bankOf f.boxes) s.first →
    (∀x∈s.first,x∉sourceRows f.boxes) → (∀x∈later,x∉sourceRows f.boxes ∧ x∉s.first) →
    (∀x∈sourceRows f.boxes,x∈G.records) → (∀x∈s.first++later,x∈G.records) →
    (∀x∈G.records,unit x=w x.edge) →
    (s.replay,chosenBoundary c f s.replay (.reference (c.group j) l))∈(tracedEntry c (.reference (c.group j) l) f).support →
    c.degreeLimit j l=cfg.degreeLimit l ∧
      ∀v,c.score f.colors f.censors (advance f.boxes vote s.first) j l (s.observed c j f vote) v=
       cfg.size l*refEstimate cfg l (s.batch c j f vote).reference v := by
  intro a j recipe Y g G w unit f vote s later l active c prev rule cfg fitsOld newRows unread held physical units replay
  exact tuned_tag_score t I n cap o i p G w unit f vote s later l active fitsOld newRows unread held physical units
    (observed_old_tags c j l (c.group j).val f vote s (fun _ _=>rfl) replay)

end MatchingPTAS.CausalCall
