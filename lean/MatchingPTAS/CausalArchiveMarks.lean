import MatchingPTAS.CausalOuterFault

/-! The marks on a sparse incoming archive are restrictions of the clock
field on all original edges. The archive cardinality controls the error,
even when the graph itself is dense. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources PriceRound OuterCut Improvement LocalPatterns EndpointSample Concentration
open scoped Classical NNReal ENNReal
variable {n m : ℕ}

def archiveEdge (H : Finset (Edge n)) : Fin H.card ↪ Edge n :=
  H.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (·∈H))

theorem archive_image (H : Finset (Edge n)) : univ.image (archiveEdge H)=H := by
  ext e
  constructor
  · intro h;obtain ⟨i,_,rfl⟩:=mem_image.mp h;exact (H.equivFin.symm i).property
  · intro h
    refine mem_image.mpr ⟨H.equivFin ⟨e,h⟩,mem_univ _,?_⟩
    change (H.equivFin.symm (H.equivFin ⟨e,h⟩)).val=e
    simp

theorem archive_hits (H : Finset (Edge n)) (id : Edge n↪Fin m) (z : Fin m→Bool) :
    hits (archiveEdge H) (fun j=>z (id (archiveEdge H j)))=H.filter (fun e=>z (id e)) := by
  ext e;simp only [hits,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,h,rfl⟩;exact ⟨(H.equivFin.symm j).property,h⟩
  · rintro ⟨inside,h⟩
    obtain ⟨i,_,hi⟩:=mem_image.mp ((archive_image H).symm ▸ inside)
    exact ⟨i,hi.symm ▸ h,hi⟩

theorem TuningInput.outer_archive_risk {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ)
    (o : Fin (outerRounds t.gain)) {Γ : Type} (G P H : Finset (Edge n)) (id : Edge n ↪ Fin m) (w : Edge n→ℕ)
    (feasible : Feasible G P) (best : mass w P=opt G w) (bounds : ∀e∈G,1≤w e ∧ w e≤W)
    (source : H⊆G) (r : ℝ) (x : ℕ) (bench : r≤mass w P)
    (rp : 0≤r) (sparse : (H.card:ℝ)≤((t.outerFactor I o+1:ℕ):ℝ)*r) (gate : (t.rankGate I).value x≤r)
    (future : (Fin m→Bool)→ColorBlock n→PMF Γ) (E : Set Γ) :
    let a:=t.outerAt I o
    let mark:=outerMark t.ε t.positive W t.weight (t.outerFactor I o) t.time t.duration
    let prior:=independentFields (fun _ : Fin m=>sampleCoin mark.prob mark.atMostOne)
    let colors:=outerLottery n a.seedTime
    (∀z∈prior.support,let sample:=H.filter (fun e=>z (id e))
      ((EligibilityStability.removed H sample a.degree).card:ℝ)≤t.gain/(8*W)*r→
      ∀u∈colors.support,outerReady G H (seedOutput (trim (clear (coveredVertices sample) H) a.degree) w a.seedLimit ∅ u.1)
        P w u.2 t.ε t.gain→∀v∈(future z u).support,v∉E) →
    ((prior.bind fun z=>colors.bind (future z)).toOuterMeasure E).toReal≤
      ((a.seedTime:ℝ)+2)*Real.exp (-(x:ℝ)) := by
  intro a mark prior colors safe
  have src : univ.image (archiveEdge H)⊆G:=(archive_image H).symm ▸ source
  apply t.outer_field_risk I o G P w feasible best bounds (archiveEdge H) ((archiveEdge H).trans id)
    src r x bench rp sparse gate future E
  intro z hz mask cheap u hu good
  change ¬t.gain/(8*W)*r<((EligibilityStability.removed (univ.image (archiveEdge H)) (hits (archiveEdge H)
      (fun j=>z (id (archiveEdge H j)))) a.degree).card:ℝ) at cheap
  rw [archive_image,archive_hits] at cheap
  apply safe z hz (le_of_not_gt cheap) u hu
  simpa only [mask,Function.Embedding.trans_apply,archive_image,archive_hits] using good

end MatchingPTAS.CausalCall
