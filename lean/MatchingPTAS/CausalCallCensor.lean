import MatchingPTAS.CausalCallReplay
import MatchingPTAS.StageProjection
import MatchingPTAS.EligibilityProgress

/-! Project the conditional mixed-time law to the original edges of the
currently fixed sparse subgraph. Thus the number of coordinates in the
endpoint-censor and ball-moment bounds is the sparse edge count. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength ClockHistory Concentration EndpointSample PriceRound
open scoped NNReal
variable {n k cap h m : ℕ} {T : Type} [Fintype T] [DecidableEq T]

def hits (e : Fin h → Edge n) (z : Fin h → Bool) := (univ.filter (fun i=>z i)).image e

theorem after_hits (e : Fin h → Edge n) (z : Fin h → Bool) :
    clear (coveredVertices (hits e z)) (univ.image e)=remaining e z := by
  classical
  have each (v) : v∉coveredVertices (hits e z) ↔ survives e v z := by
    rw [mem_coveredVertices]
    simp only [hits,mem_image,mem_filter,mem_univ,true_and,survives,incidentLabels]
    constructor
    · intro hx
      apply decide_eq_true
      intro i hi
      by_cases hz : z i
      · exact (hx ⟨e i,⟨i,hz,rfl⟩,hi⟩).elim
      · simpa using hz
    · intro hx h
      have hx := of_decide_eq_true hx
      obtain ⟨_,⟨i,hi,rfl⟩,inc⟩ := h
      have h0 := hx i inc
      simp [hi] at h0
  ext f; simp [clear,remaining,each]

theorem actual_censor_law (bank : Bank n k cap) (f : Fin k → Record n → Bool)
    (U : Finset (Record n)) (code : Edge n ↪ Fin m)
    (seen : Fin m → Option T)
    (held : ∀ x∈(retained bank).toFinset,(seen (code x.edge)).isSome=true)
    (unseen : ∀ x∈U,(seen (code x.edge)).isSome=false)
    (rest short : Finset T) (hr : rest.Nonempty) (small : short ⊆ rest)
    (p : ℝ≥0) (hp : p≤1) (rate : (short.card:ℝ)/rest.card=(p:ℝ))
    (e : Fin h ↪ Edge n) (indexes : univ.image e=edgeSet (referenceRecords bank f U))
    (g : Finset (Edge n) → ℝ) :
    (∑ z ∈ Fintype.piFinset (replayDomain seen rest),
      g (edgeSet (observedRef bank f U code (fun i => decide ((z i).1∈short))
        (fun i => decide ((z i).2∈short))))) /
        (Fintype.piFinset (replayDomain seen rest)).card =
      productMean (fun _ : Fin h => sampleCoin p hp) (fun z => g (hits e z)) := by
  classical
  let ind := e.trans code
  rw [←coordinate_projection (fun _ : Fin m => sampleCoin p hp) ind (fun z => g (hits e z))]
  rw [←mixed_coin seen rest short hr small p hp rate]
  congr 1
  apply sum_congr rfl
  intro z _
  congr 1
  let phase (t : T) : Option Bool := if t∈short then some true else none
  have eq (t : T) : decide (phase t=some true)=decide (t∈short) := by
    by_cases ht : t∈short <;> simp [phase,ht]
  have obs := (physical_marks bank f (fun _=>true) U code seen held unseen phase z).1
  simp_rw [eq] at obs
  rw [obs,←indexes]
  ext a
  simp only [stageReference,hits,mem_image,mem_filter,mem_univ,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,rfl⟩,yes⟩
    exact ⟨i,by simpa [phase,ind] using yes,rfl⟩
  · rintro ⟨i,yes,rfl⟩
    exact ⟨⟨i,rfl⟩,by simpa [phase,ind] using yes⟩

/-- Observables of the actual surviving sparse graph have exactly the
product law used by the checked CensorMoments concentration theorem. -/
theorem actual_survivor_law (bank : Bank n k cap) (f : Fin k → Record n → Bool)
    (U : Finset (Record n)) (code : Edge n ↪ Fin m) (seen : Fin m → Option T)
    (held : ∀ x∈(retained bank).toFinset,(seen (code x.edge)).isSome=true)
    (unseen : ∀ x∈U,(seen (code x.edge)).isSome=false)
    (rest short : Finset T) (hr : rest.Nonempty) (small : short ⊆ rest)
    (p : ℝ≥0) (hp : p≤1) (rate : (short.card:ℝ)/rest.card=(p:ℝ))
    (e : Fin h ↪ Edge n) (indexes : univ.image e=edgeSet (referenceRecords bank f U))
    (g : Finset (Edge n) → ℝ) :
    (∑ z ∈ Fintype.piFinset (replayDomain seen rest),
      g (clear (coveredVertices (edgeSet (observedRef bank f U code (fun i => decide ((z i).1∈short))
        (fun i => decide ((z i).2∈short))))) (edgeSet (referenceRecords bank f U)))) /
        (Fintype.piFinset (replayDomain seen rest)).card =
      productMean (fun _ : Fin h => sampleCoin p hp) (fun z => g (remaining e z)) := by
  have eq:=actual_censor_law bank f U code seen held unseen rest short hr small p hp rate e indexes
    (fun D => g (clear (coveredVertices D) (edgeSet (referenceRecords bank f U))))
  simpa only [←indexes,after_hits] using eq

end MatchingPTAS.CausalCall
