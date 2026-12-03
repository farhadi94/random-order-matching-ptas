import MatchingPTAS.CensorMoments

/-! Simultaneous degree thresholds via a single surviving degree moment. -/
namespace MatchingPTAS.EndpointSample
open Finset LocalPatterns
variable {n m : ℕ}

theorem remaining_degree_le (e : Fin m → Edge n) (z : Fin m → Bool) (v : Fin n) :
    (incident (remaining e z) v).card ≤ (incidentLabels e v).card := by
  classical
  apply (Finset.card_le_card (t := (incidentLabels e v).image e) _).trans Finset.card_image_le
  intro f hf
  obtain ⟨hrem,hv⟩ := Finset.mem_filter.mp hf
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hrem).1
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hv⟩)

/-- The right side is independent of D. A high-probability upper bound on
this one moment controls *all* degree cutoffs at once. -/
theorem bad_neighborhoods (e : Fin m → Edge n) (z : Fin m → Bool) (r D b : ℕ) :
    (Finset.univ.filter (fun v => ∃ u ∈ ball (remaining e z) v r,
      D < (incident (remaining e z) u).card)).card * D^b ≤
    ∑ v ∈ active e z, (1+2*(incidentLabels e v).card)^(r+b) := by
  classical
  let H := remaining e z
  let A := active e z
  let d := fun v => 2*(incidentLabels e v).card
  have fromDegree : ∀ u, (incident H u).card ≤ d u := fun u =>
    (remaining_degree_le e z u).trans (by dsimp [d]; omega)
  have support {v : Fin n} (u : Fin n) (hu : u ∈ ball H v r)
      (hd : D < (incident H u).card) : v ∈ A := by
    by_contra hn
    have hball := inactive_ball hn r
    have huv : u = v := by simpa [H,hball] using hu
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < (incident H u).card by omega)
    have ⟨hrem,hinc⟩ := Finset.mem_filter.mp hf
    exact hn (huv ▸ ends_active hrem hinc)
  have h := (neighborhood_moments H d (original_degree_bound e z) r D b A A
    (fun _ hv => surviving_ball hv r)).2
  apply (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)).trans h
  intro v hv
  obtain ⟨u,hu,hd⟩ := (Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨support u hu hd,u,hu,hd.trans_le (fromDegree u)⟩

end MatchingPTAS.EndpointSample
