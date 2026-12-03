import MatchingPTAS.CausalCallClock
import MatchingPTAS.CausalCallReplay
import MatchingPTAS.StageProjection

/-! Physical clocks have one coordinate per actual input record. The
pattern estimates may use an injection on the entire set of possible
edges. Independent dummy clock coordinates make these conventions
identical for every observable of the actual marked subgraphs. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset UnknownLength ClockPrefix Concentration
open scoped Classical
variable {m n h : ℕ} {A : Type*} {T : Type}

def physicalIndex (G : GraphInput n) (π : Equiv.Perm (Fin G.records.card)) (code : Edge n ↪ Fin m) :
    Fin G.records.card ↪ Fin m where
  toFun i:=code (recordAt G (π i)).val.edge
  inj' a b eq:=π.injective ((recordAt G).injective (Subtype.ext (record_injective G
    (recordAt G (π a)).property (recordAt G (π b)).property (code.injective eq))))

theorem physical_index_covers (G : GraphInput n) (π : Equiv.Perm (Fin G.records.card)) (code : Edge n ↪ Fin m)
    {e : Edge n} (input : e∈G.edges) : ∃i,physicalIndex G π code i=code e := by
  rw [←edgeSet_records G] at input
  obtain ⟨x,hx,rfl⟩:=mem_image.mp input
  refine ⟨π.symm ((recordAt G).symm ⟨x,hx⟩),?_⟩
  change code (recordAt G (π (π.symm ((recordAt G).symm ⟨x,hx⟩)))).val.edge=code x.edge
  simp

def pad (ids : Fin h ↪ Fin m) (z : Fin h→A) (other : A) (i : Fin m) : A :=
  if hi : ∃j,ids j=i then z hi.choose else other

theorem pad_read (ids : Fin h ↪ Fin m) (z : Fin h→A) (other : A) (i : Fin h) :
    pad ids z other (ids i)=z i := by
  have hi : ∃j,ids j=ids i := ⟨i,rfl⟩
  unfold pad;rw [dif_pos hi,ids.injective hi.choose_spec]

theorem input_projection [Fintype A] (ids : Fin h ↪ Fin m) (μ : PMF A) (other : A) (f : (Fin m→A)→ℝ)
    (uses : ∀x y,(∀i,x (ids i)=y (ids i))→f x=f y) :
    productMean (fun _ : Fin m=>μ) f=productMean (fun _ : Fin h=>μ) (fun z=>f (pad ids z other)) := by
  rw [←coordinate_projection (fun _ : Fin m=>μ) ids (fun z=>f (pad ids z other))]
  congr 1;funext z;apply uses;intro i;rw [pad_read]

theorem marked_uses_input (G : GraphInput n) (π : Equiv.Perm (Fin G.records.card)) (code : Edge n ↪ Fin m)
    (H J : Finset (Edge n)) (hH : H ⊆ G.edges) (hJ : J ⊆ G.edges)
    (z y : Fin m→Option Bool)
    (agree : ∀i,z (physicalIndex G π code i)=y (physicalIndex G π code i)) :
    stageReference H code z=stageReference H code y ∧ stageCandidate J code z=stageCandidate J code y := by
  have on (e : Edge n) (he : e∈G.edges) : z (code e)=y (code e) := by
    obtain ⟨i,id⟩:=physical_index_covers G π code he
    rw [←id];exact agree i
  constructor
  · ext e;by_cases h : e∈H
    · simp [stageReference,h,on e (hH h)]
    · simp [stageReference,h]
  · ext e;by_cases h : e∈J
    · simp [stageCandidate,h,on e (hJ h)]
    · simp [stageCandidate,h]

/-- The physical rectangle below has exactly as many coordinates as the
original input. Its pushforward supplies the full-code stage law that
is used by the estimator, for any original sparse reference and public
candidate subgraph fixed from this call's prior history. -/
theorem original_rect_stage [Fintype T] [DecidableEq T]
    (G : GraphInput n) (π : Equiv.Perm (Fin G.records.card)) (code : Edge n ↪ Fin m)
    (H J : Finset (Edge n)) (hH : H ⊆ G.edges) (hJ : J ⊆ G.edges)
    (seen : Fin G.records.card→Option T) (rest : Finset T) (hr : rest.Nonempty)
    (phase : T→Option Bool) (μ : PMF (Option Bool))
    (rate : ∀ b, ((rest.filter (fun t=>phase t=b)).card:ℝ)/rest.card=(μ b).toReal)
    (f : Finset (Edge n)→Finset (Edge n)→ℝ) :
    let ids:=physicalIndex G π code
    (∑ z∈Fintype.piFinset (replayDomain seen rest),
      let actual:=pad ids (fun i=>phase (mixedTime seen i (z i))) none
      f (stageReference H code actual) (stageCandidate J code actual))/
        (Fintype.piFinset (replayDomain seen rest)).card=
    productMean (fun _ : Fin m=>μ) (fun full=>f (stageReference H code full) (stageCandidate J code full)) := by
  intro ids
  let g (full : Fin m→Option Bool) := f (stageReference H code full) (stageCandidate J code full)
  have cert (x y) (agree : ∀i,x (ids i)=y (ids i)) : g x=g y := by
    obtain ⟨hh,hj⟩:=marked_uses_input G π code H J hH hJ x y agree
    simp [g,hh,hj]
  exact (mixed_law seen rest hr phase μ rate (fun z=>g (pad ids z none))).trans (input_projection ids μ none g cert).symm

end MatchingPTAS.CausalCall
