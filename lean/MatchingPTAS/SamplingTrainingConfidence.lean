import MatchingPTAS.SamplingHistoryUnion

/-! # Training confidence with first failures and separate future-window losses

An inductive stage estimate only needs control on transcripts satisfying all
previous *measurable* stage properties. Events concerning the remaining stream
through the final freeze enter a separate union bound.
-/
noncomputable section
namespace MatchingPTAS.Sampling
open Finset
variable {Ω H : Type*} [DecidableEq Ω] [DecidableEq H]

def firstStage (bad : ℕ → Finset Ω) (i : ℕ) : Finset Ω :=
  (bad i).filter (fun w => ∀ j < i, w ∉ bad j)

theorem firstStage_union (bad : ℕ → Finset Ω) (N : ℕ) :
    (range N).biUnion (firstStage bad) = (range N).biUnion bad := by
  ext w; constructor
  · intro h; obtain ⟨i,hi,hw⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hw).1⟩
  · intro h; have h' : ∃ i, i<N ∧ w ∈ bad i := by simpa only [mem_biUnion,mem_range] using h
    let i := Nat.find h'
    have hi := Nat.find_spec h'
    refine mem_biUnion.mpr ⟨i,mem_range.mpr hi.1,mem_filter.mpr ⟨hi.2,?_⟩⟩
    intro j hj hw; exact Nat.find_min h' hj ⟨hj.trans hi.1,hw⟩

/-- Adds a possibly nonadapted future-window or censor failure set separately.
Only tests actually measurable by the stage boundary enter `measurable`. -/
theorem training_bad_probability (worlds other : Finset Ω) (N : ℕ) (history : ℕ → Ω → H)
    (bad : ℕ → Finset Ω) (eps : ℕ → ℝ) (hε : ∀ i < N, 0 ≤ eps i) (ξ : ℝ)
    (extra : (other.card:ℝ) ≤ ξ*worlds.card) (sub : ∀ i < N, bad i ⊆ worlds)
    (measurable : ∀ i < N, ∀ w ∈ worlds, ∀ w' ∈ worlds, history i w=history i w' →
      ∀ j < i, w ∈ bad j ↔ w' ∈ bad j)
    (conditional : ∀ i < N, ∀ w ∈ worlds, (∀ j < i, w ∉ bad j) →
      (((bad i).filter (fun w' => history i w'=history i w)).card:ℝ) ≤
      eps i*((worlds.filter (fun w' => history i w'=history i w)).card:ℝ)) :
    ((other ∪ (range N).biUnion bad).card:ℝ) ≤ (ξ+∑ i ∈ range N, eps i)*worlds.card := by
  classical
  have fiber (i : ℕ) (hi : i ∈ range N) (h : H) (hh : h ∈ worlds.image (history i)) :
      ((((firstStage bad i).filter (fun w => history i w=h)).card):ℝ) ≤ eps i*((worlds.filter (fun w => history i w=h)).card:ℝ) := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hh
    have hN := mem_range.mp hi
    by_cases good : ∀ j < i, w ∉ bad j
    · have filt : (firstStage bad i).filter (fun w' => history i w'=history i w) ⊆
          (bad i).filter (fun w' => history i w'=history i w) := by
        intro w' hm; obtain ⟨h1,h2⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2⟩
      exact (show (((firstStage bad i).filter (fun w' => history i w'=history i w)).card:ℝ) ≤
        ((bad i).filter (fun w' => history i w'=history i w)).card by exact_mod_cast Finset.card_le_card filt).trans (conditional i hN w hw good)
    · have emp : (firstStage bad i).filter (fun w' => history i w'=history i w) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro w' hm
        obtain ⟨h1,eq⟩ := mem_filter.mp hm; obtain ⟨hb,prev⟩ := mem_filter.mp h1
        exact good (fun j hj hbad => prev j hj ((measurable i hN w' (sub i hN hb) w hw eq j hj).mpr hbad))
      rw [emp,Finset.card_empty,Nat.cast_zero]; exact mul_nonneg (hε i hN) (Nat.cast_nonneg _)
  have U := adaptive_history_union (range N) worlds history (firstStage bad) eps
    (fun i hi w hw => sub i (mem_range.mp hi) (mem_filter.mp hw).1) fiber
  rw [firstStage_union] at U
  have card : ((other ∪ (range N).biUnion bad).card:ℝ) ≤ other.card+((range N).biUnion bad).card := by
    exact_mod_cast Finset.card_union_le other ((range N).biUnion bad)
  nlinarith

/-- A stage estimate may require an initial reference moment bound. Its bad
event is gated on this observable initial condition; the complement is charged
separately. This does not gate on failures involving future labels. -/
theorem initial_gate_fiber (worlds initial : Finset Ω) (history : ℕ → Ω → H) (bad : ℕ → Finset Ω)
    (i : ℕ) (w : Ω) (eps : ℝ) (heps : 0 ≤ eps)
    (sub : bad i ⊆ worlds) (initialKnown : ∀ w' ∈ worlds, history i w'=history i w → (w' ∈ initial ↔ w ∈ initial))
    (previous : ∀ j < i, w ∉ bad j \ initial)
    (accurate : w ∉ initial → (∀ j < i, w ∉ bad j) →
      (((bad i).filter (fun w' => history i w'=history i w)).card:ℝ) ≤ eps*((worlds.filter (fun w' => history i w'=history i w)).card:ℝ)) :
    (((bad i \ initial).filter (fun w' => history i w'=history i w)).card:ℝ) ≤ eps*((worlds.filter (fun w' => history i w'=history i w)).card:ℝ) := by
  classical
  by_cases h : w ∈ initial
  · have emp : (bad i \ initial).filter (fun w' => history i w'=history i w) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro w' hh
      obtain ⟨hb,eq⟩ := mem_filter.mp hh
      obtain ⟨hbi,hout⟩ := mem_sdiff.mp hb
      exact hout ((initialKnown w' (sub hbi) eq).mpr h)
    rw [emp,card_empty,Nat.cast_zero]; exact mul_nonneg heps (Nat.cast_nonneg _)
  · have inc : (bad i \ initial).filter (fun w' => history i w'=history i w) ⊆ (bad i).filter (fun w' => history i w'=history i w) := by
      intro x hx; obtain ⟨hb,eq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_sdiff.mp hb).1,eq⟩
    exact (show (((bad i \ initial).filter (fun w' => history i w'=history i w)).card:ℝ) ≤ ((bad i).filter (fun w' => history i w'=history i w)).card
      by exact_mod_cast Finset.card_le_card inc).trans (accurate h (fun j hj hb => previous j hj (mem_sdiff.mpr ⟨hb,h⟩)))

end MatchingPTAS.Sampling
