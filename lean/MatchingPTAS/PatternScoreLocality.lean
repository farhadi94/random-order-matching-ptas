import MatchingPTAS.PatternScore

/-! The physical supports in the expansion of the squared surrogate are
rooted. Each additional degree factor uses one more layer of incident edges. -/
namespace MatchingPTAS.LocalPatterns
variable {n : ℕ}

theorem coeff_support_view (Q : Finset (Edge n)) (v : Fin n) (r : ℕ)
    (rule : Finset (Edge n) → ℚ) (hn : coeff (fun T => rule (view T v r)) Q ≠ 0) :
    Q ⊆ view Q v (r+1) := by
  classical
  intro e he
  have touch : ∃ u ∈ ball Q v r, e.Incident u := by
    by_contra! h
    exact hn (coeff_zero_remote Q v r rule he h)
  obtain ⟨u,hu,eu⟩ := touch
  have reach (w) (ew : e.Incident w) : w ∈ ball Q v (r+1) :=
    (mem_ball_succ _ _ _ _).mpr (Or.inr ⟨u,hu,e,he,eu,ew⟩)
  exact Finset.mem_filter.mpr ⟨he,reach _ (Or.inl rfl),reach _ (Or.inr rfl)⟩

private theorem support_in_ball {Q H : Finset (Edge n)} (sub : Q ⊆ H)
    (v : Fin n) (r : ℕ) (rule : Finset (Edge n) → ℚ)
    (hn : coeff (fun T => rule (view T v r)) Q ≠ 0) {w : Fin n} (hw : w ∈ coveredVertices Q) :
    w ∈ ball H v (r+1) := by
  classical
  obtain ⟨e,he,ew⟩ := mem_coveredVertices.mp hw
  obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp (coeff_support_view Q v r rule hn he)
  exact ball_sub sub _ _ (ew.elim (fun h => h ▸ hl) (fun h => h ▸ hr))

private theorem incident_same_in_view (H : Finset (Edge n)) (v w : Fin n) (r : ℕ)
    (hw : w ∈ ball H v r) : incident (view H v (r+1)) w = incident H w := by
  classical
  ext e
  unfold incident
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he,ew⟩
    exact ⟨(Finset.mem_filter.mp he).1, ew⟩
  · rintro ⟨he,ew⟩
    have reach (u) (eu : e.Incident u) := (mem_ball_succ H v u r).mpr (Or.inr ⟨w,hw,e,he,ew,eu⟩)
    exact ⟨Finset.mem_filter.mpr ⟨he, reach _ (Or.inl rfl),reach _ (Or.inr rfl)⟩,ew⟩

theorem rawScore_locality (H : Finset (Edge n)) (v : Fin n) (r d : ℕ)
    (P : Polynomial ℚ) (rule : Finset (Edge n) → ℚ) :
    let f := fun T => rule (view T v r)
    rawScore P f d (view H v (r+2)) = rawScore P f d H := by
  classical
  intro f
  let V := view H v (r+2)
  have sub : V ⊆ H := Finset.filter_subset _ _
  rw [raw_on_ambient P f d sub]
  unfold rawScore
  apply Finset.sum_congr rfl
  intro Q hQ
  have hqh := Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1
  by_cases hz : coeff f Q = 0
  · simp [hz]
  · have vertices : ∀ w ∈ coveredVertices Q, w ∈ ball H v (r+1) :=
      fun _ hw => support_in_ball hqh v r rule hz hw
    have inV : Q ⊆ V := by
      intro e he
      exact Finset.mem_filter.mpr ⟨hqh he,ball_grows H v (Nat.le_succ _) (vertices _ (mem_coveredVertices.mpr ⟨e,he,Or.inl rfl⟩)),
        ball_grows H v (Nat.le_succ _) (vertices _ (mem_coveredVertices.mpr ⟨e,he,Or.inr rfl⟩))⟩
    rw [show monomial Q V = 1 by simp [monomial,inV],mul_one]
    congr 1
    apply Finset.prod_congr rfl
    intro w hw
    rw [incident_same_in_view H v w (r+1) (vertices w hw)]

end MatchingPTAS.LocalPatterns
