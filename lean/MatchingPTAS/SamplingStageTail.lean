import MatchingPTAS.SamplingGraphEstimator
import MatchingPTAS.SamplingStageEvents

/-! # Aggregate one-scale concentration for the estimators on the bounded-degree graphs

The centers of the bad events are the unsampled signed sums, and every coordinate
is the single categorical clock of its physical edge. The total weight bound is on
the number of candidate edges and the quadratic weight budget, not on vertex count.
-/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns Real
variable {n m : ℕ}

/-- The threshold and exponent expose all geometric, probability, and incidence
parameters. Isolates have identically zero error, even in a huge ambient universe. -/
theorem bounded_stage_outliers (H J : Finset (Edge n)) (disjoint : Disjoint H J) (R K B Vb D : ℕ)
    (hB : ∀ w, (ball H w R).card ≤ B) (hview : ∀ w, (view H w R).card ≤ Vb)
    (hinc : ∀ v, (incident J v).card ≤ D) (hD : ∀ v, (neighbors J v).card ≤ D) (hDpos : 0 < D)
    (code : Edge n ↪ Fin m) (a b C : ℚ) (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 1) (hC : 0 < C)
    (coef : ∀ v, NeighborTerm H J v R K → ℚ) (hcoef : ∀ v i, |coef v i| ≤ C)
    (weight : Fin n → ℝ) (W : ℝ) (hweight : ∀ v, 0 ≤ weight v ∧ weight v ≤ W) (hW : 0 < W)
    (hgraph : 0 < (H ∪ J).card) (u : ℚ) (hu : 0 < u) (s : ℝ) (hs : 0 ≤ s) :
    let w (v) (i : NeighborTerm H J v R K) := coef v i / (a^((tagSupport code i).card)*b)
    let test (v : Fin n) (x : ℚ) := decide (u ≤ |x - ∑ i, coef v i|)
    let V := ((D*(1+Vb) : ℕ):ℝ)*((((1+B)*((K+1)*(1+Vb)^K) : ℕ):ℝ)*(C:ℝ)/((a:ℝ)^K*(b:ℝ)))^2
    let P := 2*exp (-2*(u:ℝ)^2/V)
    productMean (fun _ : Fin m => phaseLaw a b ha.le hb.le hab)
      (fun z => if P*(4*J.card + ∑ v, (weight v-1)^2) + s ≤ eventWeight weight (stageEvent H J R K code w test) z then 1 else 0) ≤
      exp (-2*s^2/((H ∪ J).card * (((2+B*D : ℕ):ℝ)*W)^2)) := by
  classical
  dsimp only
  let w (v) (i : NeighborTerm H J v R K) := coef v i / (a^((tagSupport code i).card)*b)
  let test (v : Fin n) (x : ℚ) := decide (u ≤ |x - ∑ i, coef v i|)
  let V := ((D*(1+Vb) : ℕ):ℝ)*((((1+B)*((K+1)*(1+Vb)^K) : ℕ):ℝ)*(C:ℝ)/((a:ℝ)^K*(b:ℝ)))^2
  let P := 2*exp (-2*(u:ℝ)^2/V)
  let A : Finset (Fin n) := J.biUnion (fun e => {e.lo,e.hi})
  let ρ (v : Fin n) : ℝ := if v ∈ A then P else 0
  let μ := phaseLaw a b ha.le hb.le hab
  have rare (v : Fin n) : productMean (fun _ : Fin m => μ) (fun z => if stageEvent H J R K code w test v z then 1 else 0) ≤ ρ v := by
    by_cases hv : v ∈ A
    · simpa only [stageEvent, test, w, decide_eq_true_eq, ρ, if_pos hv, μ, P, V] using
        bounded_graph_estimator_tail H J disjoint v R K B Vb D hB hview (hinc v) hDpos code a b C ha hb hab hC (coef v) (hcoef v) u hu.le
    · let : IsEmpty (NeighborTerm H J v R K) := ⟨fun i => by
        obtain ⟨j, hj, _⟩ := mem_biUnion.mp i.property
        obtain ⟨hjJ, hjv⟩ := mem_filter.mp hj
        exact hv (mem_biUnion.mpr ⟨j, hjJ, by simpa [Edge.Incident] using hjv⟩)⟩
      have empty : (univ : Finset (NeighborTerm H J v R K)) = ∅ := Finset.univ_eq_empty
      have zero (z) : stageEvent H J R K code w test v z = false := by
        simp only [stageEvent, test, termSum, empty, Finset.sum_empty, sub_self, abs_zero]; simp [hu.not_ge]
      simp [zero, ρ, hv, productMean_explicit]
  have hc : A.card ≤ 2*J.card := by simpa [A, Nat.mul_comm] using Finset.card_biUnion_le_card_mul J (fun e => ({e.lo,e.hi} : Finset (Fin n))) 2 (fun _ _ => Finset.card_le_two)
  have hweightSum : (∑ v ∈ A, weight v) ≤ 4*J.card + ∑ v, (weight v-1)^2 := by
    have hh := Finset.sum_le_sum (s := A) (fun v _ => (show weight v ≤ 2+(weight v-1)^2 by nlinarith [sq_nonneg (weight v-3/2)]))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hh
    have hx : (∑ v ∈ A, (weight v-1)^2) ≤ ∑ v, (weight v-1)^2 := Finset.sum_le_univ_sum_of_nonneg (fun v => sq_nonneg _)
    have hcard : (A.card:ℝ) ≤ 2*J.card := by exact_mod_cast hc
    linarith
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hmean : (∑ v, weight v*ρ v) ≤ P*(4*J.card+∑ v, (weight v-1)^2) := by
    calc
      _ = (∑ v ∈ A, weight v)*P := by simp only [ρ, mul_ite, mul_zero, ← Finset.sum_filter]; simp [Finset.sum_mul]
      _ ≤ _ := by rw [mul_comm _ P]; exact mul_le_mul_of_nonneg_left hweightSum hP
  apply le_trans _ (stageEvent_total H J R K B D hB hD code w test _ weight W hweight ρ rare s hs hW hgraph)
  apply product_mono; intro z
  change (if P*(4*J.card+∑ v, (weight v-1)^2)+s ≤ _ then 1 else 0) ≤ _
  split_ifs <;> linarith

end MatchingPTAS.Concentration
