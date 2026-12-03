import MatchingPTAS.EndpointSample
import MatchingPTAS.BallCharge

/-! Bridge between independent endpoint sampling and the actual residual graph.
All nontrivial rooted balls lie in the set of surviving, originally nonisolated
vertices. Their sizes can be charged to moments of their original degrees. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open Finset LocalPatterns

variable {n m : ℕ}

def remaining (e : Fin m → Edge n) (z : Fin m → Bool) : Finset (Edge n) :=
  (univ.image e).filter (fun f => survives e f.lo z && survives e f.hi z)

def active (e : Fin m → Edge n) (z : Fin m → Bool) : Finset (Fin n) :=
  (coveredVertices (univ.image e)).filter (fun v => survives e v z)

theorem ends_active {e : Fin m → Edge n} {z : Fin m → Bool} {f : Edge n}
    (h : f ∈ remaining e z) {v : Fin n} (hi : f.Incident v) : v ∈ active e z := by
  have h1 := (Finset.mem_filter.mp h).1
  have h2 := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp h).2
  exact Finset.mem_filter.mpr ⟨mem_coveredVertices.mpr ⟨f,h1,hi⟩,
    hi.elim (fun hl => hl ▸ h2.1) (fun hr => hr ▸ h2.2)⟩

theorem surviving_ball {e : Fin m → Edge n} {z : Fin m → Bool}
    {v : Fin n} (hv : v ∈ active e z) (r : ℕ) : ball (remaining e z) v r ⊆ active e z := by
  induction r with
  | zero => simpa [ball] using hv
  | succ r ih =>
    intro u hu
    rcases (mem_ball_succ _ _ _ _).mp hu with hu | ⟨w, _, f, hf, _, fu⟩
    · exact ih hu
    · exact ends_active hf fu

theorem inactive_ball {e : Fin m → Edge n} {z : Fin m → Bool}
    {v : Fin n} (hv : v ∉ active e z) (r : ℕ) : ball (remaining e z) v r = {v} := by
  induction r with
  | zero => rfl
  | succ r ih =>
    ext u
    rw [mem_ball_succ, ih]
    constructor
    · rintro (h | ⟨w,hw,f,hf,fw,fu⟩)
      · exact h
      · have hwv := Finset.mem_singleton.mp hw
        exact False.elim (hv (hwv ▸ ends_active hf fw))
    · exact Or.inl

/-- Every neighbor of v lies on a surviving edge with one of the original incident
labels. Counting both endpoints also covers steps from v back to itself. -/
theorem original_degree_bound (e : Fin m → Edge n) (z : Fin m → Bool) (v : Fin n) :
    (neighbors (remaining e z) v).card ≤ 2*(incidentLabels e v).card := by
  classical
  apply (Finset.card_le_card (t := coveredVertices ((incidentLabels e v).image e)) _).trans
    ((card_coveredVertices_le _).trans (Nat.mul_le_mul_left _ Finset.card_image_le))
  intro u hu
  obtain ⟨f,hf,fv,fu⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hf).1
  have hi : i ∈ incidentLabels e v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fv⟩
  exact mem_coveredVertices.mpr ⟨e i, Finset.mem_image_of_mem _ hi, fu⟩

theorem squared_balls (e : Fin m → Edge n) (z : Fin m → Bool) (r : ℕ) :
    (∑ v, ((ball (remaining e z) v r).card-1)^2) ≤
      ∑ v ∈ active e z, (1+2*(incidentLabels e v).card)^(r+2*r) := by
  classical
  let H := remaining e z
  let A := active e z
  have h := (neighborhood_moments H _ (original_degree_bound e z) r 0 0 A A
    (fun _ hv => surviving_ball hv r)).1
  calc
    _ = ∑ v ∈ A, ((ball H v r).card-1)^2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      simp [H, inactive_ball hv r]
    _ ≤ ∑ v ∈ A, (ball H v r).card^2 := Finset.sum_le_sum (fun v _ =>
      Nat.pow_le_pow_left (Nat.sub_le _ _) 2)
    _ ≤ _ := h

end MatchingPTAS.EndpointSample
