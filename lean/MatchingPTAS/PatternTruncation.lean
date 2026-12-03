import MatchingPTAS.PatternDegree
import MatchingPTAS.LocalSupport
import MatchingPTAS.SmallMatching

/-! Exact rooted pattern expansion after imposing the degree cutoff. Its
coefficients can be evaluated on the labeled support alone. -/
namespace MatchingPTAS.LocalPatterns

variable {n : ℕ}

noncomputable def trim (H : Finset (Edge n)) (d : ℕ) : Finset (Edge n) :=
  H.filter (fun e => (incident H e.lo).card ≤ d ∧ (incident H e.hi).card ≤ d)

private theorem incident_mono {G H : Finset (Edge n)} (sub : G ⊆ H) (v : Fin n) :
    incident G v ⊆ incident H v := by
  classical
  intro e he
  obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨sub he,hv⟩

theorem trim_degree (H : Finset (Edge n)) (d : ℕ) (v : Fin n) :
    (incident (trim H d) v).card ≤ d := by
  classical
  by_cases h : (incident H v).card ≤ d
  · exact (Finset.card_le_card (incident_mono (Finset.filter_subset _ _) v)).trans h
  · have hz : incident (trim H d) v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨ht, hv⟩ := Finset.mem_filter.mp he
      have hd := (Finset.mem_filter.mp ht).2
      rcases hv with rfl | rfl
      · exact h hd.1
      · exact h hd.2
    simp [hz]

theorem neighbors_card_le_twice_incident (H : Finset (Edge n)) (v : Fin n) :
    (neighbors H v).card ≤ 2*(incident H v).card := by
  classical
  refine (Finset.card_le_card (t := coveredVertices (incident H v)) ?_).trans (card_coveredVertices_le _)
  intro w hw
  obtain ⟨e,he,ev,ew⟩ := (Finset.mem_filter.mp hw).2
  exact mem_coveredVertices.mpr ⟨e,Finset.mem_filter.mpr ⟨he,ev⟩,ew⟩

theorem subset_trim_iff {Q H : Finset (Edge n)} (sub : Q ⊆ H) (d : ℕ) :
    Q ⊆ trim H d ↔ ∀ v ∈ coveredVertices Q, (incident H v).card ≤ d := by
  constructor
  · intro h v hv
    obtain ⟨e,he,ev⟩ := mem_coveredVertices.mp hv
    obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp (h he)
    exact ev.elim (fun h => h ▸ hl) (fun h => h ▸ hr)
  · intro h e he
    exact Finset.mem_filter.mpr ⟨sub he,h _ (mem_coveredVertices.mpr ⟨e,he,Or.inl rfl⟩),
      h _ (mem_coveredVertices.mpr ⟨e,he,Or.inr rfl⟩)⟩

/-- The support size depends only on the rule radius and degree threshold.
The empty support keeps the value of the rule on an isolated vertex. -/
theorem trimmed_expansion (H : Finset (Edge n)) (v : Fin n) (r d : ℕ)
    (rule : Finset (Edge n) → ℚ) :
    let f := fun T => rule (view T v r)
    let K := (1+2*d)^r*d
    f (trim H d) = ∑ Q ∈ H.powerset.filter (fun Q => Q.card ≤ K),
      coeff f Q * ∏ w ∈ coveredVertices Q, (if (incident H w).card ≤ d then (1:ℚ) else 0) := by
  classical
  intro f K
  have prod (Q : Finset (Edge n)) (hQ : Q ⊆ H) :
      (∏ w ∈ coveredVertices Q, (if (incident H w).card ≤ d then (1:ℚ) else 0)) =
        if Q ⊆ trim H d then 1 else 0 := by
    by_cases ht : Q ⊆ trim H d
    · rw [if_pos ht]
      exact Finset.prod_eq_one (fun w hw => if_pos ((subset_trim_iff hQ d).mp ht w hw))
    · rw [if_neg ht]
      obtain ⟨w,hw,bad⟩ : ∃ w ∈ coveredVertices Q, ¬(incident H w).card ≤ d := by
        simpa using mt (subset_trim_iff hQ d).mpr ht
      exact Finset.prod_eq_zero hw (if_neg bad)
  have hz {Q : Finset (Edge n)} (ht : Q ⊆ trim H d) (hbig : ¬ Q.card ≤ K) : coeff f Q = 0 := by
    by_contra hc
    have deg (w : Fin n) := (Finset.card_le_card (incident_mono ht w)).trans (trim_degree H d w)
    exact hbig (pattern_size Q v r (2*d) d rule
      (fun w => (neighbors_card_le_twice_incident Q w).trans (Nat.mul_le_mul_left _ (deg w))) deg hc)
  calc
    _ = ∑ Q ∈ (trim H d).powerset, coeff f Q := (reconstruct _ f).symm
    _ = ∑ Q ∈ H.powerset, (if Q ⊆ trim H d then coeff f Q else 0) := by
      rw [← Finset.sum_filter]
      congr 1
      ext Q
      simp only [Finset.mem_powerset,Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans (Finset.filter_subset _ _),h⟩,And.right⟩
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro Q hQ
      rw [prod Q (Finset.mem_powerset.mp hQ)]
      by_cases ht : Q ⊆ trim H d <;> by_cases hk : Q.card ≤ K <;> simp [ht,hk]
      exact hz ht hk

end MatchingPTAS.LocalPatterns
