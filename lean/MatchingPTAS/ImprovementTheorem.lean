import MatchingPTAS.ImprovementAll
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The short-improvement lemma, with real accuracy parameter

The constants are independent of the graph and the two matchings.
This is the deterministic first half of the short local seed lemma.
-/
namespace MatchingPTAS.Improvement

theorem card_le_value {n : ℕ} (w : Edge n → ℕ) (E : Finset (Edge n))
    (positive : ∀ e ∈ E, 1 ≤ w e) : E.card ≤ value w E := by
  calc
    _ = ∑ _e ∈ E, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum positive

/-- For every fixed positive accuracy and positive integer weight bound,
there exist a length bound and a positive packing density. Any two physical
matchings whose weight gap exceeds the specified fraction of the benchmark
have this many vertex-disjoint strict improvements. Each is an ordered
alternating path or even cycle in their symmetric difference.

`Ω` need only upper-bound the comparison matching's weight; in particular
the bounded-integer optimum can be used. -/
theorem short_improvement_lemma (a : ℝ) (ha : 0 < a) (W : ℕ) (hW : 0 < W) :
    ∃ (L : ℕ) (c : ℝ), 0 < c ∧
    ∀ (n : ℕ) (M P : Finset (Edge n)) (w : Edge n → ℕ) (Ω : ℕ),
      IsMatching M → IsMatching P →
      (∀ e ∈ M ∪ P, 1 ≤ w e ∧ w e ≤ W) →
      value w P ≤ Ω → (value w M : ℝ) + a * Ω ≤ value w P →
      ∃ sets : Finset (Finset (Fin n)), c * Ω ≤ sets.card ∧
        (∀ s ∈ sets, s.card ≤ L ∧ LocalGain M P w s ∧ OrderedGain M P w s) ∧
        (∀ s ∈ sets, ∀ t ∈ sets, s ≠ t → Disjoint s t) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1/a)
  have hqR : 0 < (q : ℝ) := (by positivity : 0 < (1/a : ℝ)).trans hq
  have hqN : 0 < q := by exact_mod_cast hqR
  have hqa : 1 ≤ (q : ℝ) * a := (div_le_iff₀ ha).mp hq.le
  let C := 128 * (W*q)^2
  have hC : 0 < (C : ℝ) := by dsimp [C]; positivity
  refine ⟨64*W*q, 1/C, by positivity, ?_⟩
  intro n M P w Ω hm hp weights benchmark gap
  have hmc : M.card ≤ Ω := by
    have wc := card_le_value w M (fun e he => (weights e (Finset.mem_union_left _ he)).1)
    have r : (value w M : ℝ) ≤ value w P := by
      have hprod : 0 ≤ a * Ω := mul_nonneg ha.le (Nat.cast_nonneg _)
      linarith
    have nr : value w M ≤ value w P := by exact_mod_cast r
    exact wc.trans (nr.trans benchmark)
  have hpc := (card_le_value w P (fun e he => (weights e (Finset.mem_union_right _ he)).1)).trans benchmark
  have integerGap : Ω + q * value w M ≤ q * value w P := by
    have r : (Ω : ℝ) + q*(value w M : ℝ) ≤ q*(value w P : ℝ) := by
      calc
        _ ≤ ((q : ℝ)*a)*Ω + q*(value w M : ℝ) := by
          have h := mul_le_mul_of_nonneg_right hqa (Nat.cast_nonneg Ω)
          linarith
        _ = (q : ℝ) * ((value w M : ℝ) + a*Ω) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left gap hqR.le
    exact_mod_cast r
  obtain ⟨sets,qty,localG,dis⟩ := many_ordered_short_exchanges hm hp w W q Ω hW hqN
    (fun e he => (weights e (Finset.mem_union_right _ he)).2) hmc hpc integerGap
  refine ⟨sets, ?_, localG,dis⟩
  have realQty : (Ω : ℝ) ≤ (C : ℝ) * (sets.card : ℝ) := by exact_mod_cast qty
  rw [show (1/(C:ℝ)) * (Ω:ℝ) = Ω/C by ring, div_le_iff₀ hC]
  simpa only [mul_comm] using realQty

end MatchingPTAS.Improvement
