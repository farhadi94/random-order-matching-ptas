import MatchingPTAS.PatternScoreLocality

/-! The polynomial surrogate reproduces the local answer at an isolated root.
This ensures that isolated vertices do not contribute to the error budget. -/
namespace MatchingPTAS.LocalPatterns
variable {n : ℕ}

theorem isolated_ball {H : Finset (Edge n)} (v : Fin n) (h : ∀ e ∈ H, ¬e.Incident v) (r : ℕ) :
    ball H v r = {v} := by
  induction r with
  | zero => rfl
  | succ r ih =>
    ext w
    rw [mem_ball_succ, ih]
    constructor
    · rintro (hw | ⟨u,hu,e,he,eu,_⟩)
      · exact hw
      · have hu' := Finset.mem_singleton.mp hu
        exact False.elim (h e he (hu' ▸ eu))
    · exact Or.inl

theorem isolated_view {H : Finset (Edge n)} (v : Fin n) (h : ∀ e ∈ H, ¬e.Incident v) (r : ℕ) :
    view H v r = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have ⟨hin,hl,_⟩ := Finset.mem_filter.mp he
  rw [isolated_ball v h r] at hl
  exact h e hin (Or.inl (Finset.mem_singleton.mp hl).symm)

theorem isolate_score {H : Finset (Edge n)} (v : Fin n) (r K d : ℕ) (P : Polynomial ℚ)
    (rule : Finset (Edge n) → ℚ) (h : ∀ e ∈ H, ¬e.Incident v) :
    let f := fun T => rule (view T v r)
    rawScore P f K H = rule ∅ ∧ f (trim H d) = rule ∅ := by
  classical
  intro f
  have h0 := isolated_view (H:=∅) v (by simp) r
  have htrim := isolated_view (H:=trim H d) v (fun e he => h e (Finset.mem_filter.mp he).1) r
  constructor
  · rw [← rawScore_locality H v r K P rule,isolated_view v h]
    simp [rawScore,Finset.filter_singleton,coeff,coveredVertices,h0]
  · exact congrArg rule htrim

end MatchingPTAS.LocalPatterns
