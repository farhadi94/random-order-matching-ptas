import MatchingPTAS.Model
import MatchingPTAS.LocalPatterns
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Locality of the subgraph expansion. Only edges near the root can contribute
to a coefficient of a bounded-radius rule. -/
namespace MatchingPTAS.LocalPatterns

variable {n : ℕ}

/-- A one-edge step. Allowing a step to stay at an endpoint has no effect on the
closed balls, which also explicitly contain all vertices reached earlier. -/
def step (E : Finset (Edge n)) (v w : Fin n) : Prop :=
  ∃ e ∈ E, e.Incident v ∧ e.Incident w

noncomputable def ball (E : Finset (Edge n)) (v : Fin n) : ℕ → Finset (Fin n)
  | 0 => {v}
  | d+1 => by classical exact ball E v d ∪ Finset.univ.filter (fun w => ∃ u ∈ ball E v d, step E u w)

theorem mem_ball_succ (E : Finset (Edge n)) (v w : Fin n) (d : ℕ) :
    w ∈ ball E v (d+1) ↔ w ∈ ball E v d ∨ ∃ u ∈ ball E v d, step E u w := by
  classical simp [ball]

theorem ball_sub {A B : Finset (Edge n)} (h : A ⊆ B) (v : Fin n) (d : ℕ) :
    ball A v d ⊆ ball B v d := by
  induction d with
  | zero => exact Finset.Subset.rfl
  | succ d ih =>
    intro w hw
    rw [mem_ball_succ] at hw ⊢
    rcases hw with hw | ⟨u,hu,e,he,eu,ew⟩
    · exact Or.inl (ih hw)
    · exact Or.inr ⟨u,ih hu,e,h he,eu,ew⟩

theorem ball_grows (E : Finset (Edge n)) (v : Fin n) {a b : ℕ} (hab : a ≤ b) :
    ball E v a ⊆ ball E v b := by
  induction b, hab using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ b _ ih => exact fun _ h => (mem_ball_succ _ _ _ _).mpr (Or.inl (ih h))

/-- Inserting an edge with both endpoints outside the ambient ball leaves the
rooted ball unchanged on every subgraph of the ambient graph. -/
theorem insert_remote_ball {H T : Finset (Edge n)} {e : Edge n} (he : e ∈ H) (ht : T ⊆ H)
    (v : Fin n) (r : ℕ) (remote : ∀ u ∈ ball H v r, ¬ e.Incident u)
    {d : ℕ} (hd : d ≤ r) : ball (insert e T) v d = ball T v d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have old := ih (by omega)
    apply Finset.Subset.antisymm _ (ball_sub (Finset.subset_insert _ _) _ _)
    intro w hw
    rw [mem_ball_succ, old] at hw
    rw [mem_ball_succ]
    rcases hw with hw | ⟨u,hu,f,hf,fu,fw⟩
    · exact Or.inl hw
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · exact False.elim (remote u (ball_grows _ _ (by omega : d ≤ r) (ball_sub ht v d hu)) fu)
      · exact Or.inr ⟨u,hu,f,hf,fu,fw⟩

noncomputable def view (E : Finset (Edge n)) (v : Fin n) (r : ℕ) : Finset (Edge n) := by
  classical exact E.filter (fun e => e.lo ∈ ball E v r ∧ e.hi ∈ ball E v r)

theorem coeff_zero_remote (H : Finset (Edge n)) (v : Fin n) (r : ℕ)
    (rule : Finset (Edge n) → ℚ) {e : Edge n} (he : e ∈ H)
    (remote : ∀ u ∈ ball H v r, ¬ e.Incident u) :
    coeff (fun T => rule (view T v r)) H = 0 := by
  classical
  apply coeff_zero_of_irrelevant _ _ he
  intro T hT
  have ht : T ⊆ H := hT.trans (Finset.erase_subset _ _)
  have hball := insert_remote_ball he ht v r remote (le_refl r)
  apply congrArg rule
  ext f
  simp only [view, Finset.mem_filter, hball]
  constructor
  · rintro ⟨hf,hl,hr⟩
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact False.elim (remote _ (ball_sub ht v r hl) (Or.inl rfl))
    · exact ⟨hf,hl,hr⟩
  · rintro ⟨hf,hl,hr⟩
    exact ⟨Finset.mem_insert_of_mem hf,hl,hr⟩

noncomputable def neighbors (E : Finset (Edge n)) (v : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (step E v)

noncomputable def incident (E : Finset (Edge n)) (v : Fin n) : Finset (Edge n) := by
  classical exact E.filter (fun e => e.Incident v)

theorem ball_card (H : Finset (Edge n)) (v : Fin n) (r D : ℕ)
    (hdeg : ∀ u, (neighbors H u).card ≤ D) : (ball H v r).card ≤ (1+D)^r := by
  classical
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    let S := ball H v r
    have sub : ball H v (r+1) ⊆ S ∪ S.biUnion (neighbors H) := by
      intro w hw
      rcases (mem_ball_succ _ _ _ _).mp hw with hw | ⟨u,hu,hs⟩
      · exact Finset.mem_union_left _ hw
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u,hu, by simpa [neighbors] using hs⟩)
    calc
      _ ≤ (S ∪ S.biUnion (neighbors H)).card := Finset.card_le_card sub
      _ ≤ S.card + (S.biUnion (neighbors H)).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card*D := Nat.add_le_add_left
        (Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => hdeg u)) _
      _ = S.card*(1+D) := by ring
      _ ≤ (1+D)^r*(1+D) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

/-- On bounded-degree inputs, every nonzero coefficient involves a bounded number
of original edges. The two bounds separately count adjacent vertices and edges. -/
theorem pattern_size (H : Finset (Edge n)) (v : Fin n) (r D d : ℕ)
    (rule : Finset (Edge n) → ℚ)
    (hdeg : ∀ u, (neighbors H u).card ≤ D) (hedges : ∀ u, (incident H u).card ≤ d)
    (hc : coeff (fun T => rule (view T v r)) H ≠ 0) :
    H.card ≤ (1+D)^r*d := by
  classical
  have sub : H ⊆ (ball H v r).biUnion (incident H) := by
    intro e he
    by_contra h
    apply hc (coeff_zero_remote H v r rule he ?_)
    intro u hu hinc
    exact h (Finset.mem_biUnion.mpr ⟨u,hu, Finset.mem_filter.mpr ⟨he,hinc⟩⟩)
  exact (Finset.card_le_card sub).trans
    ((Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => hedges u)).trans
      (Nat.mul_le_mul_right _ (ball_card H v r D hdeg)))

end MatchingPTAS.LocalPatterns
