import MatchingPTAS.SamplingOriginalChronology
import MatchingPTAS.SamplingTunedReference

/-! The frozen policy of the actual numbered program is the acquisition
driver's stamp on that group's observed original records. Only provenance
of the input continuation and the ordinary initial state are required. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver Acquisition Concentration LocalPatterns PriceRound OuterCut UnknownLength
open scoped Classical

set_option maxHeartbeats 1400000 in
theorem tuned_departure {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap m D : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) :
    let a:=t.program I n scoreDen
    let j:=assigned o i.val I (priceID p)
    let recipe:=a.recipes j
    let Y:=t.innerAt I o i
    let g:=Y.design
    let N:=g.stages n
    ∀(G : GraphInput n)(w : Edge n→ℕ)(unit : Record n→ℕ)(f term : Frame n a.K cap a.B)
      (h out : FullHistory n a.K cap a.B) (guard : Frame n a.K cap a.B→Bool)
      (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket a.K D) (s : ℕ→StageWindows n) (later : List (Record n)),
    let c:=a.code (cap:=cap) unit
    let vote:=promisedVotes c f D id tab
    let allRows:=earlierRecords s N++later
    let prev:=clear f.censors[recipe.oldCensor.val] (edgeSet (CausalCall.tagged f.boxes vote recipe.oldStart allRows.toFinset))
    let rule:=frozenAnswer recipe w (markSide f.colors recipe.cut) (recipe.seedBits.map (markSide f.colors)) prev
    let cfg:=trainingConfig g.par Y.radius Y.degree rule (g.level n) (g.size n) (g.degree n)
    (∀f',guard f'=true→shapeGuard f'=true) → (∀x∈G.records,unit x=w x.edge) →
    (∀x∈sourceRows f.boxes,x∈G.records) → (∀x∈allRows,x∈G.records ∧ x∉sourceRows f.boxes) → allRows.Nodup →
    h.current=some f → out.current=some term → f.scratch[j.val]=.frozen (initial n) →
    out∈(ticketOps c guard D id tab (trainingOps (c.group j) s N++cellOps (.freeze (c.group j) N) []) h).support →
    ∃r : ℕ→List (Record n), (∀l<N,recorded c guard D id tab s j h out f r l) ∧
      let ss:=sampleSequence s r
      let fr:=trainingFrames c j vote ss f
      term.policies[j.val]=some ⟨N,(run cfg (fun l=>(ss l).batch c j (fr l) vote) N).stamp⟩ := by
  intro a j recipe Y g N G w unit f term h out guard id tab s later c vote allRows prev rule cfg safe units old input once start stop arrays can
  obtain ⟨r,marked,room,read⟩:=executed_policy c guard safe D id tab s j N f term h out start can stop cfg arrays
  let ss:=sampleSequence s r
  let frames:=trainingFrames c j vote ss f
  refine ⟨r,marked,?_⟩
  have correct (l : ℕ) (hl : l<N) :
      c.degreeLimit j l=cfg.degreeLimit l ∧
      ∀v,c.score (frames l).colors (frames l).censors (advance (frames l).boxes vote (ss l).first) j l
        ((ss l).observed c j (frames l) vote) v=cfg.size l*refEstimate cfg l ((ss l).batch c j (frames l) vote).reference v := by
    obtain ⟨tail,part⟩:=original_partition s N l hl later
    let fr:=frames l
    have facts:=chronological_tags c j vote s r f l recipe.oldStart G allRows tail part once
      (fun x hx=>(input x hx).2) (fun x hx=>(input x hx).1) old (room l hl)
    obtain ⟨unchanged,newRows,fresh,held,orig⟩:=facts
    have came := (marked l hl).2.1
    have localRule : frozenAnswer recipe w (markSide fr.colors recipe.cut) (recipe.seedBits.map (markSide fr.colors))
        (clear fr.censors[recipe.oldCensor.val] (edgeSet (CausalCall.tagged fr.boxes vote recipe.oldStart ((ss l).first++tail).toFinset)))=rule := by
      have fixed := frozen_fields c j vote ss f l
      change CausalCall.tagged fr.boxes vote recipe.oldStart ((ss l).first++tail).toFinset=_ at unchanged
      rw [unchanged,show fr.colors=f.colors from fixed.1,show fr.censors=f.censors from fixed.2]
    have identified:=tuned_observed_score t I n cap o i p G w unit fr vote (ss l) tail l hl
      (room l hl) newRows fresh held orig units came
    change c.degreeLimit j l=(trainingConfig g.par Y.radius Y.degree _ (g.level n) (g.size n) (g.degree n)).degreeLimit l ∧
      ∀v,c.score fr.colors fr.censors (advance fr.boxes vote (ss l).first) j l ((ss l).observed c j fr vote) v=
        (g.size n l)*refEstimate (trainingConfig g.par Y.radius Y.degree _ (g.level n) (g.size n) (g.degree n)) l
        ((ss l).batch c j fr vote).reference v at identified
    rw [localRule] at identified
    exact identified
  exact read (fun l hl=>(correct l hl).1) (fun l hl=>(correct l hl).2)

end MatchingPTAS.CausalCall
