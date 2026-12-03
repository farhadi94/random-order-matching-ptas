import MatchingPTAS.SamplingLoadTransfer
import Mathlib.Tactic

/-! # Deficit and excess budgets at the end of training

Only aggregate score error and aggregate missing load are charged. The potential
comparison endpoints may be chosen after seeing all the training intervals.
-/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For moderate normal-load cap `b`, the total overload of the true suffix
mass is at most the L¹ score discrepancy plus exceptional eligible load. -/
theorem suffix_excess_budget (C E : Finset V) (trueLoad eligibleLoad suffix : V → ℝ)
    (b A B : ℝ) (hb : 0 ≤ b) (helig : ∀ v, 0 ≤ eligibleLoad v) (restricted : ∀ v, suffix v ≤ eligibleLoad v)
    (outside : ∀ v ∉ C, suffix v = 0) (normal : ∀ v ∈ C, v ∉ E → trueLoad v ≤ b)
    (score : ∑ v ∈ C, |eligibleLoad v-trueLoad v| ≤ A) (exc : ∑ v ∈ E, eligibleLoad v ≤ B) :
    ∑ v, max (suffix v-b) 0 ≤ A+B := by
  have point (v : V) : max (suffix v-b) 0 ≤ (if v ∈ C then |eligibleLoad v-trueLoad v| else 0) + (if v ∈ E then eligibleLoad v else 0) := by
    by_cases hc : v ∈ C
    · rw [if_pos hc]; by_cases he : v ∈ E
      · rw [if_pos he]; apply max_le <;> linarith [restricted v, helig v, abs_nonneg (eligibleLoad v-trueLoad v)]
      · rw [if_neg he, add_zero]; apply max_le <;> linarith [restricted v, normal v hc he, le_abs_self (eligibleLoad v-trueLoad v), abs_nonneg (eligibleLoad v-trueLoad v)]
    · rw [if_neg hc, outside v hc]; split_ifs <;> simp_all
  have h := Finset.sum_le_sum (s := univ) (fun v _ => point v)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at h
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at h
  exact h.trans (add_le_add score exc)

omit [Fintype V] [DecidableEq V] in
/-- Near-tight comparison endpoints supply true suffix mass even after training
removes edges. No independence between `Q` and the observed history is used. -/
theorem suffix_endpoint_deficit (C Q : Finset V) (hQ : Q ⊆ C) (trueLoad eligibleLoad suffix : V → ℝ)
    (η A B : ℝ) (hη : 0 ≤ η) (ht : ∀ v ∈ Q, 1-η ≤ trueLoad v)
    (hs : ∀ v ∈ C, suffix v ≤ eligibleLoad v)
    (score : ∑ v ∈ C, |eligibleLoad v-trueLoad v| ≤ A) (lost : ∑ v ∈ C, (eligibleLoad v-suffix v) ≤ B) :
    ∑ v ∈ Q, max (1-suffix v) 0 ≤ Q.card*η+A+B := by
  have h0 (v : V) (hv : v ∈ Q) : max (1-suffix v) 0 ≤ η + |eligibleLoad v-trueLoad v| + (eligibleLoad v-suffix v) := by
    apply max_le <;> linarith [ht v hv, hs v (hQ hv), neg_abs_le (eligibleLoad v-trueLoad v), abs_nonneg (eligibleLoad v-trueLoad v)]
  have H := Finset.sum_le_sum (s := Q) h0
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at H
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hQ (fun v _ _ => abs_nonneg (eligibleLoad v-trueLoad v))).trans score
  have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hQ (fun v hv _ => sub_nonneg.mpr (hs v hv))).trans lost
  linarith

end MatchingPTAS.LoadTransfer
