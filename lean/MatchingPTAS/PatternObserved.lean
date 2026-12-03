import MatchingPTAS.PatternSamplingTarget
import MatchingPTAS.SamplingCrop

/-! A sampled support with nonzero coefficient is inside the observed rooted
view. Enumeration needs no access to unseen reference edges, even when removing
an edge changes which paths connect a root to its neighborhood. -/
noncomputable section
namespace MatchingPTAS.Concentration
open LocalPatterns Finset
variable {n : ℕ}

private theorem view_mono {H T : Finset (Edge n)} (sub : T ⊆ H) (v : Fin n) (r : ℕ) :
    view T v r ⊆ view H v r := by
  classical
  intro e he
  have ⟨ht,hl,hr⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨sub ht,ball_sub sub v r hl,ball_sub sub v r hr⟩

/-- For an arbitrary bounded-radius function, each nonzero coefficient is
supported inside the induced ball of its own edge set. -/
theorem nonzero_inside_view (v : Fin n) (r : ℕ) (f : Finset (Edge n) → ℚ)
    (loc : ∀ S, f (view S v r)=f S) (Q : Finset (Edge n)) (hn : coeff f Q ≠ 0) :
    Q ⊆ view Q v r := by
  classical
  intro e he
  have endpoint (x : Fin n) (ex : e.Incident x) : x ∈ ball Q v r := by
    by_contra hx
    have safe : Disjoint (ball Q v r) {x} := Finset.disjoint_singleton_right.mpr hx
    apply hn
    apply coeff_zero_of_irrelevant f Q he
    intro T ht
    have tq := ht.trans (Finset.erase_subset _ _)
    have iq := Finset.insert_subset he tq
    have same : crop (insert e T) {x} = crop T {x} := by
      ext g
      simp only [crop,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨h,lo,hi⟩
        rcases h with rfl|h
        · rcases ex with h|h
          · exact False.elim (lo h.symm)
          · exact False.elim (hi h.symm)
        · exact ⟨h,lo,hi⟩
      · rintro ⟨h,lo,hi⟩
        exact ⟨Or.inr h,lo,hi⟩
    rw [← loc (insert e T),← loc T,← crop_view Q {x} v r safe _ iq,
      ← crop_view Q {x} v r safe T tq,same]
  exact Finset.mem_filter.mpr ⟨he,endpoint e.lo (Or.inl rfl),endpoint e.hi (Or.inr rfl)⟩

/-- The inverse-probability score computed on a sample is equal to the
inverse-probability sum over all ambient supports whose labels were observed. -/
theorem observed_expansion {H T : Finset (Edge n)} (sub : T ⊆ H) (v : Fin n) (r K : ℕ)
    (f : Finset (Edge n) → ℚ) (loc : ∀ S, f (view S v r)=f S) (q : ℚ) :
    (∑ Q ∈ smallSupports (view T v r) K, coeff f Q/q^Q.card) =
      ∑ Q ∈ smallSupports (view H v r) K, if Q ⊆ T then coeff f Q/q^Q.card else 0 := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_subset
  · intro Q hQ
    obtain ⟨inView,hk⟩ := Finset.mem_filter.mp hQ
    have subQ := Finset.mem_powerset.mp inView
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (subQ.trans (view_mono sub v r)),hk⟩,
      subQ.trans (Finset.filter_subset _ _)⟩
  · intro Q hQ hmiss
    obtain ⟨inH,inT⟩ := Finset.mem_filter.mp hQ
    have zero : coeff f Q=0 := by
      by_contra hn
      exact hmiss (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((nonzero_inside_view v r f loc Q hn).trans (view_mono inT v r)), (Finset.mem_filter.mp inH).2⟩)
    simp [zero]

end MatchingPTAS.Concentration
