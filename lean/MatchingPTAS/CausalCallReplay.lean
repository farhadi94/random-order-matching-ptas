import MatchingPTAS.CausalCallClock
import MatchingPTAS.CausalCallArchive
import MatchingPTAS.ObservedStage

/-! The reference sample is made from existing in-memory records with fresh
marks and as-yet-unseen records with their physical arrival marks.
Candidate marks always use the physical arrival. These equalities hold
for each fixed assignment of the clocks, before any probability bound. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset UnknownLength Resources Concentration
variable {n k cap m : ℕ} {T : Type} [Fintype T] [DecidableEq T]

def markedRecords (H : Finset (Record n)) (code : Edge n ↪ Fin m) (pass : Fin m → Bool) :=
  H.filter (fun x => pass (code x.edge))

theorem marked_edgeSet (H : Finset (Record n)) (code : Edge n ↪ Fin m) (pass : Fin m → Bool) :
    edgeSet (markedRecords H code pass)=(edgeSet H).filter (fun e => pass (code e)) := by
  classical
  ext e
  simp only [edgeSet,markedRecords,mem_image,mem_filter]
  constructor
  · rintro ⟨x,⟨hx,good⟩,rfl⟩; exact ⟨⟨x,hx,rfl⟩,good⟩
  · rintro ⟨⟨x,hx,rfl⟩,good⟩; exact ⟨x,⟨hx,good⟩,rfl⟩

def observedRef (bank : Bank n k cap) (f : Fin k → Record n → Bool) (U : Finset (Record n))
    (code : Edge n ↪ Fin m) (phys replay : Fin m → Bool) :=
  markedRecords (retained bank).toFinset code replay ∪ markedRecords (acceptIn f U) code phys

def observedCand (f : Fin k → Record n → Bool) (test : Record n → Bool) (U : Finset (Record n))
    (code : Edge n ↪ Fin m) (phys : Fin m → Bool) :=
  markedRecords (candidateRecords f test U) code phys

omit [Fintype T] [DecidableEq T] in
theorem physical_marks (bank : Bank n k cap) (f : Fin k → Record n → Bool)
    (test : Record n → Bool) (U : Finset (Record n)) (code : Edge n ↪ Fin m)
    (seen : Fin m → Option T)
    (held : ∀ x∈(retained bank).toFinset,(seen (code x.edge)).isSome=true)
    (unseen : ∀ x∈U,(seen (code x.edge)).isSome=false)
    (phase : T → Option Bool) (z : Fin m → T × T) :
    let marks := fun i => phase (mixedTime seen i (z i))
    edgeSet (observedRef bank f U code (fun i => decide (phase (z i).1=some true))
      (fun i => decide (phase (z i).2=some true)))=stageReference (edgeSet (referenceRecords bank f U)) code marks ∧
    edgeSet (observedCand f test U code (fun i => decide (phase (z i).1=some false)))=
      stageCandidate (edgeSet (candidateRecords f test U)) code marks := by
  classical
  intro marks
  let first := fun i => decide (marks i=some true)
  let second := fun i => decide (marks i=some false)
  have href : observedRef bank f U code (fun i => decide (phase (z i).1=some true))
      (fun i => decide (phase (z i).2=some true))=markedRecords (referenceRecords bank f U) code first := by
    ext x
    simp only [observedRef,referenceRecords,markedRecords,mem_filter,mem_union,decide_eq_true_eq,first,marks]
    by_cases h : x∈(retained bank).toFinset
    · have hs := held x h
      have ou : x∉acceptIn f U := fun ha => by simpa [hs] using unseen x (mem_filter.mp ha).1
      simp [h,ou,mixedTime,hs]
    · by_cases hc : x∈acceptIn f U
      · have hs := unseen x (mem_filter.mp hc).1
        simp [h,hc,mixedTime,hs]
      · simp [h,hc]
  have hcand : observedCand f test U code (fun i => decide (phase (z i).1=some false))=
      markedRecords (candidateRecords f test U) code second := by
    ext x
    unfold observedCand markedRecords
    rw [mem_filter,mem_filter]
    by_cases hx : x∈candidateRecords f test U
    · have hs := unseen x (mem_filter.mp hx).1
      simp [hx,second,marks,mixedTime,hs]
    · simp [hx]
  rw [href,hcand,marked_edgeSet,marked_edgeSet]
  simp [stageReference,stageCandidate,first,second]

/-- Conditional joint law of what the streaming call actually reads,
including interactions between stored reference labels and future candidate
labels. The observable may use any fixed data from the prior history. -/
theorem actual_stage_law (bank : Bank n k cap) (f : Fin k → Record n → Bool)
    (test : Record n → Bool) (U : Finset (Record n)) (code : Edge n ↪ Fin m)
    (seen : Fin m → Option T)
    (held : ∀ x∈(retained bank).toFinset,(seen (code x.edge)).isSome=true)
    (unseen : ∀ x∈U,(seen (code x.edge)).isSome=false)
    (rest : Finset T) (hr : rest.Nonempty) (phase : T → Option Bool) (μ : PMF (Option Bool))
    (rate : ∀ b, ((rest.filter (fun t => phase t=b)).card:ℝ)/rest.card=(μ b).toReal)
    (g : Finset (Edge n) → Finset (Edge n) → ℝ) :
    (∑ z ∈ Fintype.piFinset (replayDomain seen rest),
      g (edgeSet (observedRef bank f U code (fun i => decide (phase (z i).1=some true))
        (fun i => decide (phase (z i).2=some true))))
        (edgeSet (observedCand f test U code (fun i => decide (phase (z i).1=some false))))) /
        (Fintype.piFinset (replayDomain seen rest)).card =
      productMean (fun _ => μ) (fun marks => g (stageReference (edgeSet (referenceRecords bank f U)) code marks)
        (stageCandidate (edgeSet (candidateRecords f test U)) code marks)) := by
  classical
  rw [←mixed_law seen rest hr phase μ rate]
  congr 1
  apply sum_congr rfl
  intro z _
  have h := physical_marks bank f test U code seen held unseen phase z
  rw [h.1,h.2]

end MatchingPTAS.CausalCall
