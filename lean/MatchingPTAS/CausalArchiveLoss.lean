import MatchingPTAS.CausalArchiveMarks
import MatchingPTAS.CausalTunedRisk

/-! The same physical mark that supplies the seed experiment controls the
outer ball moment. At inner boundaries it controls the high-degree censor.
Both statements allow an arbitrary continuation on the entire original field. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources PriceRound OuterCut Acquisition EndpointSample Concentration
open scoped Classical NNReal ENNReal
variable {m n : ℕ}

theorem mark_projection {Γ : Type} (H : Finset (Edge n)) (id : Edge n↪Fin m) (p : PMF Bool)
    (future : (Fin m→Bool)→PMF Γ) (E : Set Γ) (bad : Finset (Edge n)→Prop)
    (route : ∀z∈(independentFields (fun _ : Fin m=>p)).support,
      ¬bad (H.filter (fun e=>z (id e)))→∀v∈(future z).support,v∉E) :
    (((independentFields (fun _ : Fin m=>p)).bind future).toOuterMeasure E).toReal≤
      productMean (fun _ : Fin H.card=>p) (fun z=>if bad (hits (archiveEdge H) z) then 1 else 0) := by
  let inc:=(archiveEdge H).trans id
  let proj:=fun (z : Fin m→Bool) j=>z (inc j)
  let full:=independentFields (fun _ : Fin m=>p)
  let small:=independentFields (fun _ : Fin H.card=>p)
  let fieldBad : Set (Fin H.card→Bool):={z|bad (hits (archiveEdge H) z)}
  have eq : full.map proj=small:=project_fields _ inc
  have bound : (full.bind future).toOuterMeasure E≤(full.map proj).toOuterMeasure fieldBad:=by
    rw [PMF.toOuterMeasure_map_apply]
    apply supported_fault_le
    intro z hz good
    apply route z hz
    simpa only [Set.mem_preimage,Set.mem_setOf_eq,fieldBad,proj,inc,Function.Embedding.trans_apply,archive_hits] using good
  rw [eq] at bound
  have finite : small.toOuterMeasure fieldBad≠⊤:=by rw [PMF.toOuterMeasure_apply];exact small.tsum_coe_indicator_ne_top _
  have probability:=ENNReal.toReal_mono finite bound
  rw [finite_event_mean small fieldBad,show small=independentFields (fun _ : Fin H.card=>p) from rfl,field_mean] at probability
  exact probability

theorem TuningInput.outer_moment_fault {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ)
    (o : Fin (outerRounds t.gain)) {Γ : Type} (H : Finset (Edge n)) (id : Edge n↪Fin m)
    (r : ℝ) (x : ℕ) (logn : 1+(n:ℝ)≤Real.exp x)
    (sparse : (H.card:ℝ)≤((t.outerFactor I o+1:ℕ):ℝ)*r) (gate : (t.rankGate I).value x≤r)
    (future : (Fin m→Bool)→PMF Γ) (E : Set Γ) :
    let out:=t.outerAt I o
    let mark:=outerMark t.ε t.positive W t.weight (t.outerFactor I o) t.time t.duration
    let mu:=independentFields (fun _ : Fin m=>sampleCoin mark.prob mark.atMostOne)
    (∀z∈mu.support,ballCost (clear (coveredVertices (H.filter (fun e=>z (id e)))) H)
      (out.seedTime*(out.seedLimit+1)+1+2)≤out.moment*r→∀v∈(future z).support,v∉E)→
    ((mu.bind future).toOuterMeasure E).toReal≤Real.exp (-(x:ℝ)) := by
  intro out mark mu route
  let bad:=fun Z=>out.moment*r<ballCost (clear (coveredVertices Z) H) (out.seedTime*(out.seedLimit+1)+1+2)
  apply (mark_projection H id _ future E bad (fun z hz good=>route z hz (le_of_not_gt good))).trans
  simpa only [archive_image] using t.outer_ball_risk I o (archiveEdge H) r x logn sparse gate

theorem TuningInput.inner_censor_fault {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) {Γ : Type} (H : Finset (Edge n)) (id : Edge n↪Fin m)
    (r : ℝ) (x : ℕ) (rp : 0≤r)
    (sparse : (H.card:ℝ)≤((t.innerFactor I o i+1:ℕ):ℝ)*r) (gate : (t.rankGate I).value x≤r)
    (future : (Fin m→Bool)→PMF Γ) (E : Set Γ) :
    let out:=t.outerAt I o
    let g:=t.innerAt I o i
    let gain:=gain_choice W t.weight (τ:ℝ) t.time t.grid t.duration
    let mark:=innerMark out t.tolerance t.tolPos (t.innerFactor I o i) gain.choose gain.choose_spec.1 t.time t.duration
    let mu:=independentFields (fun _ : Fin m=>sampleCoin mark.prob mark.atMostOne)
    (∀z∈mu.support,((EligibilityStability.removed H (H.filter (fun e=>z (id e))) g.degree).card:ℝ)≤
      t.tolerance out.moment*r→∀v∈(future z).support,v∉E)→
    ((mu.bind future).toOuterMeasure E).toReal≤Real.exp (-(x:ℝ)) := by
  intro out g gain mark mu route
  let bad:=fun Z=>t.tolerance out.moment*r<((EligibilityStability.removed H Z g.degree).card:ℝ)
  apply (mark_projection H id _ future E bad (fun z hz good=>route z hz (le_of_not_gt good))).trans
  simpa only [archive_image] using t.inner_mark_risk I o i (archiveEdge H) r x rp sparse gate

end MatchingPTAS.CausalCall
