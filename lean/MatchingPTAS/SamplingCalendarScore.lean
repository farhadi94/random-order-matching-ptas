import MatchingPTAS.SamplingCalendarAgreement
import MatchingPTAS.SamplingTunedReference

/-! The score identity required by the dated transitions holds for the
actual numbered price recipe on every encountered reference sample. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver Acquisition Concentration LocalPatterns PriceRound OuterCut UnknownLength
open scoped Classical

set_option maxHeartbeats 1400000 in
theorem tuned_calendar_score {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap m : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) :
    let a:=t.program I n scoreDen
    let j:=assigned o i.val I (priceID p)
    let recipe:=a.recipes j
    let Y:=t.innerAt I o i
    let g:=Y.design
    ∀(G : GraphInput n)(w : Edge n→ℕ)(unit : Record n→ℕ)(f : Frame n a.K cap a.B)
      (vote : Record n→Vector Bool a.K)(U : Finset (Record n))(X : TrainingTest n m),
    let c:=a.code (cap:=cap) unit
    let prev:=clear f.censors[recipe.oldCensor.val] (edgeSet (CausalCall.tagged f.boxes vote recipe.oldStart U))
    let rule:=frozenAnswer recipe w (markSide f.colors recipe.cut) (recipe.seedBits.map (markSide f.colors)) prev
    X.cfg=trainingConfig g.par Y.radius Y.degree rule (g.level n) (g.size n) (g.degree n) →
    (∀x∈G.records,unit x=w x.edge) → ExactCalendarScore X G c j vote f U (g.stages n) := by
  intro a j recipe Y g G w unit f vote U X c prev rule cfg units l hl fr V rows colors censors tags orig held first fit oldTags
  let later:=(V \ rows.first.toFinset).toList
  have total : (rows.first++later).toFinset=V:=by
    rw [List.toFinset_append,show later.toFinset=V \ rows.first.toFinset from Finset.toList_toFinset _]
    ext x;simp only [mem_union,mem_sdiff];exact ⟨fun q=>q.elim (fun r=>first r) And.left,fun r=>by by_cases b : x∈rows.first.toFinset <;> tauto⟩
  have late (x) (hx : x∈later) : x∈V ∧ x∉rows.first:=by simpa [later] using hx
  have truth:=tuned_tag_score t I n cap o i p G w unit fr vote rows later l hl fit
    (fun x hx known=>(held x known).2 (first (List.mem_toFinset.mpr hx)))
    (fun x hx=>⟨fun known=>(held x known).2 (late x hx).1,(late x hx).2⟩)
    (fun x h=>(held x h).1) (fun x h=>orig (total ▸ List.mem_toFinset.mpr h)) units oldTags
  have localRule :
    frozenAnswer recipe w (markSide fr.colors recipe.cut) (recipe.seedBits.map (markSide fr.colors))
      (clear fr.censors[recipe.oldCensor.val] (edgeSet (CausalCall.tagged fr.boxes vote recipe.oldStart (rows.first++later).toFinset)))=rule := by
    rw [total,tags,colors,censors]
  rw [cfg]
  change c.degreeLimit j l=(trainingConfig g.par Y.radius Y.degree _ (g.level n) (g.size n) (g.degree n)).degreeLimit l ∧
    ∀u,c.score fr.colors fr.censors (advance fr.boxes vote rows.first) j l (rows.observed c j fr vote) u=
    (g.size n l)*refEstimate (trainingConfig g.par Y.radius Y.degree _ (g.level n) (g.size n) (g.degree n)) l
    (rows.batch c j fr vote).reference u at truth
  rw [localRule] at truth
  exact truth

end MatchingPTAS.CausalCall
