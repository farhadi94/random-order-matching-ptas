import MatchingPTAS.BallCharge
import Mathlib.Tactic

/-! # Coupling a degree-truncated graph to the original estimator

Cropping uses the same realized inclusion labels for the common physical edges.
Away from an explicit exceptional set, every sampled candidate neighbor and its
entire sampled reference view agree. The equality holds simultaneously for all
samples, so it also applies to the uncensored target at a stage.
-/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns
variable {n : ℕ}

def crop (H : Finset (Edge n)) (X : Finset (Fin n)) := H.filter fun e => e.lo ∉ X ∧ e.hi ∉ X

/-- Inclusion indicators agree on common edges: sampling and vertex cropping commute. -/
theorem crop_sample (H : Finset (Edge n)) (X : Finset (Fin n)) (keep : Edge n → Bool) :
    crop (H.filter (fun e => keep e)) X = (crop H X).filter (fun e => keep e) := by
  ext e; simp [crop]; tauto

/-- Cropping outside an ambient ball preserves every rooted view of every edge subsample. -/
theorem crop_view (H : Finset (Edge n)) (X : Finset (Fin n)) (v : Fin n) (R : ℕ)
    (safe : Disjoint (ball H v R) X) (T : Finset (Edge n)) (hT : T ⊆ H) :
    view (crop T X) v R = view T v R := by
  have hb (r : ℕ) (hr : r ≤ R) : ball (crop T X) v r = ball T v r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      apply Finset.Subset.antisymm (ball_sub (show crop T X ⊆ T from Finset.filter_subset _ _) v _) _
      intro w hw; apply (mem_ball_succ (crop T X) v w r).mpr; rw [ih (by omega)]
      rcases (mem_ball_succ _ _ _ _).mp hw with hw | ⟨u, hu, e, he, eu, ew⟩
      · exact Or.inl hw
      · have outside (x : Fin n) (ex : e.Incident x) : x ∉ X := by
          apply Finset.disjoint_left.mp safe
          apply ball_grows _ _ hr; apply ball_sub hT v (r+1)
          exact (mem_ball_succ _ _ _ _).mpr (Or.inr ⟨u, hu, e, he, eu, ex⟩)
        exact Or.inr ⟨u, hu, e, Finset.mem_filter.mpr ⟨he, outside _ (Or.inl rfl), outside _ (Or.inr rfl)⟩, eu, ew⟩
  have eq := hb R le_rfl
  ext e
  constructor
  · intro h; obtain ⟨he, hl, hr⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, eq ▸ hl, eq ▸ hr⟩
  · intro h; obtain ⟨he, hlo, hhi⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he, Finset.disjoint_left.mp safe (ball_sub hT v R hlo), Finset.disjoint_left.mp safe (ball_sub hT v R hhi)⟩, eq.symm ▸ hlo, eq.symm ▸ hhi⟩

/-- Roots whose full reference ball sees a deleted reference vertex. -/
def affectedRoots (H : Finset (Edge n)) (X : Finset (Fin n)) (R : ℕ) :=
  univ.filter fun v => ¬Disjoint (ball H v R) X

/-- Candidate vertices that can see a changed neighbor list or a changed score. -/
def cropExceptions (H J : Finset (Edge n)) (X Y : Finset (Fin n)) (R : ℕ) :=
  Y.biUnion (neighbors J) ∪ (affectedRoots H X R).biUnion (neighbors (crop J Y))

def opposite (e : Edge n) (v : Fin n) := if v = e.lo then e.hi else e.lo

private theorem opposite_incident (e : Edge n) (v : Fin n) : e.Incident (opposite e v) := by
  unfold opposite; split <;> simp [Edge.Incident]

/-- Any score computable from a bounded-radius sampled view, summed over the
sampled original candidate edges incident to `v`. The score can depend on the
root ID and every physical label in the view. -/
def neighborSum (T J : Finset (Edge n)) (v : Fin n) (R : ℕ)
    (score : Fin n → Finset (Edge n) → ℚ) : ℚ :=
  ∑ e ∈ incident J v, score (opposite e v) (view T (opposite e v) R)

theorem crop_neighborSum (H J : Finset (Edge n)) (X Y : Finset (Fin n)) (R : ℕ)
    (T A : Finset (Edge n)) (hT : T ⊆ H) (hA : A ⊆ J) (v : Fin n)
    (safe : v ∉ cropExceptions H J X Y R) (score : Fin n → Finset (Edge n) → ℚ) :
    neighborSum (crop T X) (crop A Y) v R score = neighborSum T A v R score := by
  classical
  have hind (e : Edge n) (he : e ∈ incident A v) : e ∈ crop J Y ∧ e ∈ crop A Y := by
    obtain ⟨ha, ev⟩ := mem_filter.mp he
    have h (w : Fin n) (ew : e.Incident w) : w ∉ Y := by
      intro hw; apply safe; apply Finset.mem_union_left; apply mem_biUnion.mpr
      exact ⟨w, hw, mem_filter.mpr ⟨mem_univ _, e, hA ha, ew, ev⟩⟩
    exact ⟨mem_filter.mpr ⟨hA ha, h _ (Or.inl rfl), h _ (Or.inr rfl)⟩, mem_filter.mpr ⟨ha, h _ (Or.inl rfl), h _ (Or.inr rfl)⟩⟩
  have heq : incident (crop A Y) v = incident A v := by
    ext e; constructor
    · intro he; exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩
    · intro he; exact mem_filter.mpr ⟨(hind e he).2, (mem_filter.mp he).2⟩
  unfold neighborSum; rw [heq]
  apply Finset.sum_congr rfl; intro e he; congr 1
  apply crop_view H X _ R _ T hT
  by_contra hb; apply safe; apply Finset.mem_union_right; apply mem_biUnion.mpr
  exact ⟨opposite e v, mem_filter.mpr ⟨mem_univ _, hb⟩,
    mem_filter.mpr ⟨mem_univ _, e, (hind e he).1, opposite_incident e v, (mem_filter.mp he).2⟩⟩

/-- Size of the exceptional set for the coupling. This bound is linear in the
total removed candidate degree and in the number of bad reference roots. -/
theorem cropExceptions_card (H J : Finset (Edge n)) (X Y : Finset (Fin n)) (R D : ℕ)
    (hD : ∀ w, (neighbors (crop J Y) w).card ≤ D) :
    (cropExceptions H J X Y R).card ≤ ∑ w ∈ Y, (neighbors J w).card + (affectedRoots H X R).card*D := by
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add Finset.card_biUnion_le (Finset.card_biUnion_le_card_mul _ _ D (fun w _ => hD w))

end MatchingPTAS.Concentration
