import MatchingPTAS.SamplingIsolation
import Mathlib.Tactic.FieldSimp

/-! # Unbiased estimation from successive intervals of original-edge clocks

Fix the history at the start of a stage, the candidate graph and the reference graph.
Every unseen physical label independently lands in the reference interval, the candidate
interval, or neither. A reference pattern and its candidate edge must use distinct labels.
Different terms of the estimator can overlap arbitrarily and have signed coefficients.
-/

namespace MatchingPTAS.Sampling
open Finset
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- `some true` is the reference interval and `some false` the candidate interval. -/
def phaseMass (a b : ℚ) : Option Bool → ℚ
  | some true => a
  | some false => b
  | none => 1-a-b

def clockMean (a b : ℚ) (f : (E → Option Bool) → ℚ) :=
  ∑ ω : E → Option Bool, (∏ e, phaseMass a b (ω e)) * f ω

theorem phaseMass_is_probability (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1) :
    (∀ z, 0 ≤ phaseMass a b z) ∧ (∑ z : Option Bool, phaseMass a b z) = 1 := by
  constructor
  · intro z; cases z with
    | none => simp [phaseMass]; linarith
    | some z => cases z <;> simp [phaseMass, ha, hb]
  · simp [Fintype.sum_option, phaseMass]

/-- Each physical label has exactly one interval outcome. -/
def observed (A B : Finset E) (ω : E → Option Bool) : Prop :=
  (∀ e ∈ A, ω e = some true) ∧ (∀ e ∈ B, ω e = some false)

instance (A B : Finset E) (ω : E → Option Bool) : Decidable (observed A B ω) :=
  inferInstanceAs (Decidable ((∀ e ∈ A, ω e = some true) ∧ (∀ e ∈ B, ω e = some false)))

/-- Per-label interval probabilities multiply for disjoint physical label sets. -/
theorem pattern_probability (a b : ℚ) (A B : Finset E) (hd : Disjoint A B) :
    clockMean a b (fun ω => if observed A B ω then 1 else 0) = a^A.card * b^B.card := by
  classical
  let ok (e : E) (z : Option Bool) := (e ∈ A → z = some true) ∧ (e ∈ B → z = some false)
  have ht (ω : E → Option Bool) : observed A B ω ↔ ∀ e, ok e (ω e) := by
    constructor
    · intro h e; exact ⟨h.1 e, h.2 e⟩
    · intro h; exact ⟨fun e => (h e).1, fun e => (h e).2⟩
  have hf (e : E) : (∑ z : Option Bool, phaseMass a b z * (if ok e z then 1 else 0)) =
      (if e ∈ A then a else 1) * (if e ∈ B then b else 1) := by
    by_cases hA : e ∈ A <;> by_cases hB : e ∈ B
    · exact False.elim (Finset.disjoint_left.mp hd hA hB)
    all_goals simp [Fintype.sum_option, phaseMass, ok, hA, hB]
  calc
    _ = ∑ ω : E → Option Bool, (∏ e, phaseMass a b (ω e)) * ∏ e, if ok e (ω e) then 1 else 0 := by
      apply Finset.sum_congr rfl; intro ω _; congr 1
      change (if observed A B ω then (1 : ℚ) else 0) = _
      rw [if_congr (ht ω) rfl rfl]
      exact (Fintype.prod_boole (M₀ := ℚ) (p := fun e => ok e (ω e))).symm
    _ = ∏ e, ∑ z : Option Bool, phaseMass a b z * (if ok e z then 1 else 0) := by
      simp only [← Finset.prod_mul_distrib, Fintype.prod_sum]
    _ = ∏ e, (if e ∈ A then a else 1) * (if e ∈ B then b else 1) :=
      Finset.prod_congr rfl (fun e _ => hf e)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter (s := Finset.univ) (· ∈ A) (fun _ => a),
        ← Finset.prod_filter (s := Finset.univ) (· ∈ B) (fun _ => b)]; simp

/-- If the same original edge is required in both intervals, the pattern probability
is zero. Independent resampling of roles at an overlapping label would give a wrong answer. -/
theorem overlap_impossible (a b : ℚ) (A B : Finset E) (e : E) (hA : e ∈ A) (hB : e ∈ B) :
    clockMean a b (fun ω => if observed A B ω then 1 else 0) = 0 := by
  have hn (ω : E → Option Bool) : ¬ observed A B ω := by
    intro h; have ht := h.1 e hA; have hf := h.2 e hB; grind
  simp [clockMean, hn]

/-- A rooted-pattern estimate followed by a candidate-neighbor sample is unbiased.
`marker i` is the set of physical labels in term `i`'s reference pattern. The same
candidate or reference label can appear in arbitrarily many terms. The hypotheses
`ha`, `hb` allow division by actual (possibly unequal) interval probabilities. -/
theorem neighbor_estimator_unbiased {I : Type*} [Fintype I] (a b : ℚ) (ha : 0 < a)
    (hb : 0 < b) (_hprob : a+b ≤ 1) (marker : I → Finset E) (candidate : I → E)
    (disjoint_role : ∀ i, candidate i ∉ marker i) (coef : I → ℚ) :
    clockMean a b (fun ω => ∑ i, (coef i / (a^(marker i).card * b)) *
        (if observed (marker i) {candidate i} ω then 1 else 0)) = ∑ i, coef i := by
  unfold clockMean; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  let k := coef i / (a^(marker i).card * b)
  let f (ω : E → Option Bool) : ℚ := if observed (marker i) {candidate i} ω then 1 else 0
  change (∑ ω : E → Option Bool, (∏ e, phaseMass a b (ω e)) * (k * f ω)) = coef i
  calc
    _ = k * clockMean a b f := by unfold clockMean; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
    _ = _ := by
      have hd : Disjoint (marker i) {candidate i} := by simpa using disjoint_role i
      have h := pattern_probability a b (marker i) {candidate i} hd
      rw [show clockMean a b f = a^(marker i).card * b by simpa [f] using h]
      exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ ha.ne') hb.ne')

end MatchingPTAS.Sampling
