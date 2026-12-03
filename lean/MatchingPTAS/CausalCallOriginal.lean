import MatchingPTAS.CausalCallCoordinates

/-! The actual record-level reference and candidate lists in one mixed
replay/arrival stage have the nominal estimator law using only original
input clock coordinates. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset UnknownLength Resources Concentration
open scoped Classical
variable {n k cap m : ℕ} {T : Type} [Fintype T] [DecidableEq T]

theorem original_stream_call (G : GraphInput n) (π : Equiv.Perm (Fin G.records.card))
    (code : Edge n ↪ Fin m) (b : Bank n k cap) (f : Fin k→Record n→Bool) (test : Record n→Bool)
    (U : Finset (Record n)) (heldSource : (retained b).toFinset⊆G.records) (futureSource : U⊆G.records)
    (apart : Disjoint (retained b).toFinset U) (seen : Fin G.records.card→Option T)
    (held : ∀ x∈(retained b).toFinset,(pad (physicalIndex G π code) seen none (code x.edge)).isSome=true)
    (unseen : ∀ x∈U,(pad (physicalIndex G π code) seen none (code x.edge)).isSome=false)
    (rest : Finset T) (hr : rest.Nonempty) (phase : T→Option Bool) (μ : PMF (Option Bool))
    (rate : ∀ w, ((rest.filter (fun t=>phase t=w)).card:ℝ)/rest.card=(μ w).toReal)
    (g : Finset (Edge n)→Finset (Edge n)→ℝ) :
    let ids:=physicalIndex G π code
    (∑ z∈Fintype.piFinset (replayDomain seen rest),
      let clocks:=pad ids z (hr.choose,hr.choose)
      g (edgeSet (observedRef b f U code (fun i=>decide (phase (clocks i).1=some true))
             (fun i=>decide (phase (clocks i).2=some true))))
        (edgeSet (observedCand f test U code (fun i=>decide (phase (clocks i).1=some false)))))/
        (Fintype.piFinset (replayDomain seen rest)).card=
    productMean (fun _ : Fin m=>μ) (fun v=>g (stageReference (edgeSet (referenceRecords b f U)) code v)
      (stageCandidate (edgeSet (candidateRecords f test U)) code v)) := by
  intro ids
  let H:=edgeSet (referenceRecords b f U)
  let J:=edgeSet (candidateRecords f test U)
  have sp:=sets_spec G f test b U heldSource futureSource apart
  have hH : H⊆G.edges := (image_mono Record.edge sp.1).trans_eq (edgeSet_records G)
  have hJ : J⊆G.edges := (image_mono Record.edge (sp.2.1.trans futureSource)).trans_eq (edgeSet_records G)
  apply Eq.trans _ (original_rect_stage G π code H J hH hJ seen rest hr phase μ rate g)
  congr 1
  apply sum_congr rfl
  intro z _
  let clocks:=pad ids z (hr.choose,hr.choose)
  let view:=pad ids seen none
  have part:=physical_marks b f test U code view held unseen phase clocks
  have on (i : Fin G.records.card) :
      phase (mixedTime view (ids i) (clocks (ids i)))=pad ids (fun j=>phase (mixedTime seen j (z j))) none (ids i) := by
    simp [clocks,view,mixedTime,pad_read]
  have eq:=marked_uses_input G π code H J hH hJ
    (fun i=>phase (mixedTime view i (clocks i))) (pad ids (fun j=>phase (mixedTime seen j (z j))) none) on
  exact congrArg₂ g (part.1.trans eq.1) (part.2.trans eq.2)

end MatchingPTAS.CausalCall
