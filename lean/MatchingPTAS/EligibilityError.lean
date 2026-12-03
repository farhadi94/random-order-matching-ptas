import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Deterministic error transfer from the nonnegative polynomial score to the
well-estimated eligible vertices. Applies on a fixed realization of the initial
reference sample. -/
namespace MatchingPTAS.Eligibility

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def core (F : Finset V) (h : V → ℝ) : Finset V :=
  F.filter (fun v => 1/2 ≤ h v)

noncomputable def indicator (F : Finset V) (v : V) : ℝ := if v ∈ F then 1 else 0

omit [Fintype V] in
theorem indicator_le_score (F : Finset V) (h : V → ℝ) (hpos : ∀ v, 0 ≤ h v) (v : V) :
    indicator (core F h) v ≤ 2*h v := by
  by_cases hc : v ∈ core F h
  · have hh := (Finset.mem_filter.mp hc).2
    simp only [indicator, if_pos hc]
    linarith
  · simp [indicator,hc,hpos]

theorem transfer (F : Finset V) (h : V → ℝ) (η : ℝ)
    (approx : ∑ v, |h v-indicator F v| ≤ η) :
    ((F \ core F h).card : ℝ) ≤ 2*η ∧
    ∑ v, |h v-indicator (core F h) v| ≤ 3*η := by
  let C := core F h
  let bad := F \ C
  have herr (v : V) : indicator bad v / 2 ≤ |h v - indicator F v| := by
    by_cases hm : v ∈ bad
    · obtain ⟨hf,hc⟩ := Finset.mem_sdiff.mp hm
      have hl : h v < 1/2 := lt_of_not_ge (fun hh => hc (Finset.mem_filter.mpr ⟨hf,hh⟩))
      simp [indicator,hm,hf,abs_of_nonpos (by linarith : h v-1 ≤ 0)]
      linarith
    · simp [indicator,hm]
  have count (S : Finset V) : ∑ v, indicator S v = S.card := by simp [indicator]
  have hsum := (Finset.sum_le_sum (s := Finset.univ) (fun v _ => herr v)).trans approx
  rw [← Finset.sum_div, count] at hsum
  have hbad : (bad.card : ℝ) ≤ 2*η := by linarith
  refine ⟨hbad, ?_⟩
  have hpt (v : V) : |h v-indicator C v| ≤ |h v-indicator F v| + indicator bad v := by
    have diff : |indicator F v-indicator C v| = indicator bad v := by
      by_cases hc : v ∈ C
      · have hf := (Finset.mem_filter.mp hc).1
        simp [indicator,bad,hc,hf]
      · by_cases hf : v ∈ F <;> simp [indicator,bad,hc,hf]
    rw [← diff]
    exact abs_sub_le _ _ _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpt v)
  rw [Finset.sum_add_distrib,count] at hs
  linarith

end MatchingPTAS.Eligibility
