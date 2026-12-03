import MatchingPTAS.SamplingCrop
import Mathlib.Data.Nat.Choose.Bounds

/-! # Physical-label incidences of bounded reference patterns

For a candidate vertex `v`, a term is an incident candidate edge paired with a
bounded-size reference support near its other endpoint. These bounds count both
the inputs to one estimator and the estimators that one input can change.
-/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns
variable {n : ℕ}

/-- Enumerate all possible physical supports of size at most `K` in a given view. -/
def smallSupports (U : Finset (Edge n)) (K : ℕ) := U.powerset.filter fun S => S.card ≤ K

theorem smallSupports_card (U : Finset (Edge n)) (K : ℕ) :
    (smallSupports U K).card ≤ (K+1)*(1+U.card)^K := by
  classical
  have sub : smallSupports U K ⊆ (range (K+1)).biUnion (fun k => U.powersetCard k) := by
    intro S h; obtain ⟨hU, hK⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨S.card, mem_range.mpr (by omega), Finset.mem_powersetCard.mpr ⟨mem_powerset.mp hU, rfl⟩⟩
  have hk (j : ℕ) (hj : j ∈ range (K+1)) : (U.powersetCard j).card ≤ (1+U.card)^K := by
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega : U.card ≤ 1+U.card) _).trans
      (Nat.pow_le_pow_right (by omega) (by simpa using hj)))
  simpa using (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ hk)

/-- A rooted view contains at most the total incident support of its ball. -/
theorem view_card_le (H : Finset (Edge n)) (w : Fin n) (R B d : ℕ)
    (hB : (ball H w R).card ≤ B) (hd : ∀ u, (incident H u).card ≤ d) : (view H w R).card ≤ B*d := by
  classical
  have sub : view H w R ⊆ (ball H w R).biUnion (incident H) := by
    intro e he; obtain ⟨h, hl, _⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨e.lo, hl, mem_filter.mpr ⟨h, Or.inl rfl⟩⟩
  exact (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => hd u)).trans (Nat.mul_le_mul_right _ hB))

/-- Candidate neighbors of a fixed vertex are distinct in the project’s simple graph. -/
theorem opposite_injective (J : Finset (Edge n)) (v : Fin n) : Set.InjOn (fun e => opposite e v) (incident J v) := by
  classical
  intro e he f hf h
  have ev := (Finset.mem_filter.mp he).2; have fv := (Finset.mem_filter.mp hf).2
  rcases ev with ev | ev <;> rcases fv with fv | fv
  · exact Edge.ext (ev.symm.trans fv) (by simpa only [opposite, if_pos ev, if_pos fv] using h)
  · have hn : v ≠ f.lo := fv ▸ ne_of_gt f.lt
    simp only [opposite, if_pos ev, if_neg hn] at h; have := e.lt; have := f.lt; omega
  · have hn : v ≠ e.lo := ev ▸ ne_of_gt e.lt
    simp only [opposite, if_neg hn, if_pos fv] at h; have := e.lt; have := f.lt; omega
  · have hn : v ≠ e.lo := ev ▸ ne_of_gt e.lt; have hm : v ≠ f.lo := fv ▸ ne_of_gt f.lt
    exact Edge.ext (by simpa only [opposite, if_neg hn, if_neg hm] using h) (ev.symm.trans fv)

/-- A tag `(j,S)` describes the candidate label and the reference labels in one term. -/
def tagged (H : Finset (Edge n)) (A : Finset (Edge n)) (v : Fin n) (R K : ℕ) :=
  A.biUnion fun j => (smallSupports (view H (opposite j v) R) K).image (Prod.mk j)

def touched (H J : Finset (Edge n)) (v : Fin n) (R : ℕ) : Finset (Edge n) :=
  incident J v ∪ (incident J v).biUnion (fun j => view H (opposite j v) R)

def chargedTerms (H J : Finset (Edge n)) (v : Fin n) (R K : ℕ) (e : Edge n) :=
  (tagged H (incident J v) v R K).filter fun a => e = a.1 ∨ e ∈ a.2

private theorem tagged_card (H A : Finset (Edge n)) (v : Fin n) (R K Vb : ℕ)
    (hV : ∀ w, (view H w R).card ≤ Vb) :
    (tagged H A v R K).card ≤ A.card*((K+1)*(1+Vb)^K) := by
  apply Finset.card_biUnion_le_card_mul; intro j _
  apply Finset.card_image_le.trans; apply (smallSupports_card _ _).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (hV _) _) _)

private theorem tagged_spec {H A : Finset (Edge n)} {v : Fin n} {R K : ℕ} {a : Edge n × Finset (Edge n)} :
    a ∈ tagged H A v R K ↔ a.1 ∈ A ∧ a.2 ∈ smallSupports (view H (opposite a.1 v) R) K := by
  constructor
  · intro h; obtain ⟨j, hj, ha⟩ := mem_biUnion.mp h; obtain ⟨S, hs, heq⟩ := mem_image.mp ha; cases heq; exact ⟨hj, hs⟩
  · intro h; exact mem_biUnion.mpr ⟨a.1, h.1, mem_image.mpr ⟨a.2, h.2, rfl⟩⟩

/-- At fixed `v`, only these physical clocks can influence a pattern estimate. -/
theorem charged_touched {H J : Finset (Edge n)} {v : Fin n} {R K : ℕ} {e : Edge n}
    (h : (chargedTerms H J v R K e).Nonempty) : e ∈ touched H J v R := by
  obtain ⟨a, ha⟩ := h; obtain ⟨hs, he⟩ := mem_filter.mp ha; have ht := tagged_spec.mp hs
  rcases he with he | he
  · exact mem_union_left _ (he ▸ ht.1)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨a.1, ht.1, mem_powerset.mp (mem_filter.mp ht.2).1 he⟩)

theorem touched_card (H J : Finset (Edge n)) (v : Fin n) (R D Vb : ℕ)
    (hD : (incident J v).card ≤ D) (hV : ∀ w, (view H w R).card ≤ Vb) :
    (touched H J v R).card ≤ D*(1+Vb) := by
  apply (Finset.card_union_le _ _).trans
  have h := Finset.card_biUnion_le_card_mul (incident J v) (fun j => view H (opposite j v) R) Vb (fun j _ => hV _)
  calc
    _ ≤ D + D*Vb := Nat.add_le_add hD (h.trans (Nat.mul_le_mul_right _ hD))
    _ = _ := by ring

/-- One reference label occurs near at most `B` different candidate neighbors.
Each contributes at most `(K+1)(1+Vb)^K` tags. A candidate label may also contribute
its own set of tags, without any disjointness hypothesis in this count. -/
theorem chargedTerms_card (H J : Finset (Edge n)) (v : Fin n) (R K B Vb : ℕ)
    (hB : ∀ w, (ball H w R).card ≤ B) (hV : ∀ w, (view H w R).card ≤ Vb) (e : Edge n) :
    (chargedTerms H J v R K e).card ≤ (1+B)*((K+1)*(1+Vb)^K) := by
  classical
  let A := incident J v
  let S := A.filter fun j => e.lo ∈ ball H (opposite j v) R
  have hf : S.card ≤ B := by
    apply le_trans _ (hB e.lo)
    refine Finset.card_le_card_of_injOn (fun j => opposite j v) (fun j hj => ball_symm R (mem_filter.mp hj).2) ?_
    exact (opposite_injective J v).mono (fun j hj => (mem_filter.mp hj).1)
  have sub : chargedTerms H J v R K e ⊆ tagged H (insert e S) v R K := by
    intro a ha; obtain ⟨h, he⟩ := mem_filter.mp ha; obtain ⟨hj, hs⟩ := tagged_spec.mp h
    apply tagged_spec.mpr; refine ⟨?_, hs⟩; rcases he with he | he
    · exact mem_insert.mpr (Or.inl he.symm)
    · have hev := mem_powerset.mp (mem_filter.mp hs).1 he
      exact mem_insert_of_mem (mem_filter.mpr ⟨hj, (mem_filter.mp hev).2.1⟩)
  exact (Finset.card_le_card sub).trans ((tagged_card H _ v R K Vb hV).trans
    (Nat.mul_le_mul_right _ (by have := Finset.card_insert_le e S; omega)))

/-- Conversely a changed physical label affects at most `2+B*D` different target
vertices whenever every sampled candidate neighborhood has size at most `D`. -/
theorem affected_estimates_card (H J : Finset (Edge n)) (R K B D : ℕ)
    (hB : ∀ w, (ball H w R).card ≤ B) (hD : ∀ v, (neighbors J v).card ≤ D) (e : Edge n) :
    (univ.filter fun v => (chargedTerms H J v R K e).Nonempty).card ≤ 2+B*D := by
  classical
  let C : Finset (Fin n) := {e.lo, e.hi}
  let T := (ball H e.lo R).biUnion (neighbors J)
  have hsub : (univ.filter fun v => (chargedTerms H J v R K e).Nonempty) ⊆ C ∪ T := by
    intro v hv; obtain ⟨a, ha⟩ := (mem_filter.mp hv).2
    obtain ⟨hj, he⟩ := mem_filter.mp ha; obtain ⟨hi, hs⟩ := tagged_spec.mp hj
    rcases he with he | he
    · have hv' : e.Incident v := he ▸ (mem_filter.mp hi).2
      exact mem_union_left _ (by simpa [C, Edge.Incident] using hv')
    · have hev := mem_powerset.mp (mem_filter.mp hs).1 he
      have hb := ball_symm R (mem_filter.mp hev).2.1
      have ho : a.1.Incident (opposite a.1 v) := by unfold opposite; split <;> simp [Edge.Incident]
      exact mem_union_right _ (mem_biUnion.mpr ⟨_, hb, mem_filter.mpr ⟨mem_univ _, a.1, (mem_filter.mp hi).1, ho, (mem_filter.mp hi).2⟩⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le C T).trans
    (Nat.add_le_add Finset.card_le_two ((Finset.card_biUnion_le_card_mul _ _ _ (fun w _ => hD w)).trans (Nat.mul_le_mul_right _ (hB _)))))

end MatchingPTAS.Concentration
