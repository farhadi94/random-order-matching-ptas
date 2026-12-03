import MatchingPTAS.SamplingSuffixLoad
import MatchingPTAS.SamplingDegreeRemoval

/-! # Physical mass and space of the suffix archive

Edges meeting the well-estimated eligible vertices charge a vertex cover or their
outside endpoint. Every edge with two outside endpoints charges the first endpoint
to leave the active set, and thus uses just one departure-scale degree at that vertex.
-/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset LocalPatterns Concentration
variable {n : ℕ}

private def gets (C : Finset (Fin n)) (x : Edge n → ℝ) (e : Edge n) (v : Fin n) : ℝ := by
  classical exact if e.Incident v then x e*eligible C (opposite e v) else 0

private theorem gets_nonneg (C : Finset (Fin n)) (x : Edge n → ℝ) (hx : ∀ e, 0 ≤ x e) (e : Edge n) (v : Fin n) :
    0 ≤ gets C x e v := by
  classical
  unfold gets eligible
  split_ifs <;> simp [hx]

/-- Each suffix edge meeting `C` pays into either `Z∩C` or `Cᶜ`, where `Z` is a
fixed vertex cover. The remaining sum has both endpoints outside `C`. -/
theorem mass_by_endpoints (S : Finset (Edge n)) (C Z : Finset (Fin n)) (cover : ∀ e ∈ S, e.lo ∈ Z ∨ e.hi ∈ Z)
    (x : Edge n → ℝ) (hx : ∀ e, 0 ≤ x e) :
    ∑ e ∈ S, x e ≤ (∑ v ∈ Z ∩ C, edgeLoad S x (eligible C) v) +
      (∑ v ∈ Cᶜ, edgeLoad S x (eligible C) v) + ∑ e ∈ internalEdges S Cᶜ, x e := by
  classical
  have non (T : Finset (Fin n)) (e : Edge n) : 0 ≤ ∑ v ∈ T, gets C x e v := Finset.sum_nonneg (fun v _ => gets_nonneg C x hx e v)
  have hl (e : Edge n) (he : e.hi ∈ C) : gets C x e e.lo = x e := by simp [gets, Edge.Incident, opposite, eligible, he]
  have hr (e : Edge n) (he : e.lo ∈ C) : gets C x e e.hi = x e := by simp [gets, Edge.Incident, opposite, eligible, he, ne_of_gt e.lt]
  have pay (T : Finset (Fin n)) (e : Edge n) (v : Fin n) (hv : v ∈ T) (eq : gets C x e v = x e) : x e ≤ ∑ u ∈ T, gets C x e u := by
    rw [← eq]; exact Finset.single_le_sum (fun u _ => gets_nonneg C x hx e u) hv
  have point (e : Edge n) (he : e ∈ S) : x e ≤ (∑ v ∈ Z ∩ C, gets C x e v) +
      (∑ v ∈ Cᶜ, gets C x e v) + (if e.lo ∈ Cᶜ ∧ e.hi ∈ Cᶜ then x e else 0) := by
    by_cases l : e.lo ∈ C <;> by_cases r : e.hi ∈ C
    · simp only [mem_compl, l, r, not_true_eq_false, and_self, if_false, add_zero]
      rcases cover e he with z | z
      · linarith [pay (Z ∩ C) e _ (mem_inter.mpr ⟨z,l⟩) (hl e r), non Cᶜ e]
      · linarith [pay (Z ∩ C) e _ (mem_inter.mpr ⟨z,r⟩) (hr e l), non Cᶜ e]
    · simp [l,r]; linarith [pay Cᶜ e _ (mem_compl.mpr r) (hr e l), non (Z ∩ C) e]
    · simp [l,r]; linarith [pay Cᶜ e _ (mem_compl.mpr l) (hl e r), non (Z ∩ C) e]
    · simp [l,r]; linarith [non (Z ∩ C) e, non Cᶜ e]
  have h := Finset.sum_le_sum (s := S) point
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at h
  rw [Finset.sum_comm (s := S) (t := Z ∩ C), Finset.sum_comm (s := S) (t := Cᶜ)] at h
  exact h

/-- Each outside-only edge pays at most the cumulative-rate bound at its original
owner's exit. The `degree` bound is required only for the edge's single assigned
owner, and that ownership can break ties arbitrarily. -/
theorem outside_mass_by_exit (S : Finset (Edge n)) (U : Finset (Fin n)) (N : ℕ) (owner : Edge n → Fin n)
    (out : ∀ e ∈ S, owner e ∈ U) (exit : Fin n → ℕ) (valid : ∀ v ∈ U, exit v < N)
    (x : Edge n → ℝ) (D : ℕ → ℝ) (hD : ∀ i < N, 0 < D i) (A : ℝ) (hA : 0 ≤ A)
    (rate : ∀ e ∈ S, x e ≤ A/D (exit (owner e))) (degree : ℕ → Fin n → ℕ)
    (inc : ∀ v ∈ U, (S.filter (fun e => owner e = v)).card ≤ degree (exit v) v)
    (tail : ℕ → ℝ) (overscale : ∀ i < N, ∑ v, (if D i < degree i v then (degree i v : ℝ) else 0) ≤ tail i) :
    ∑ e ∈ S, x e ≤ U.card*A + ∑ i ∈ range N, (A/D i)*tail i := by
  classical
  let high (i : ℕ) (v : Fin n) : ℝ := if D i < degree i v then (degree i v:ℝ) else 0
  have hn (i : ℕ) (v : Fin n) : 0 ≤ high i v := by dsimp [high]; split <;> positivity
  have hd (i : ℕ) (hi : i<N) : 0 ≤ A/D i := div_nonneg hA (hD i hi).le
  have atv (v : Fin n) (hv : v ∈ U) : (∑ e ∈ S.filter (fun e => owner e = v), x e) ≤ A + (A/D (exit v))*high (exit v) v := by
    let i := exit v
    have hf := Finset.sum_le_sum (s := S.filter (fun e => owner e = v)) (fun e he =>
      (show x e ≤ A/D i by simpa only [(mem_filter.mp he).2] using rate e (mem_filter.mp he).1))
    rw [Finset.sum_const, nsmul_eq_mul] at hf
    have hdeg := mul_le_mul_of_nonneg_right (show ((S.filter fun e => owner e = v).card:ℝ) ≤ degree i v by exact_mod_cast inc v hv) (hd i (valid v hv))
    apply (hf.trans hdeg).trans
    by_cases hh : D i < degree i v
    · simp only [show exit v = i from rfl, high, if_pos hh]; nlinarith
    · simp only [show exit v = i from rfl, high, if_neg hh, mul_zero, add_zero]
      have hb := mul_le_mul_of_nonneg_right (le_of_not_gt hh) (hd i (valid v hv))
      rw [mul_div_cancel₀ _ (hD i (valid v hv)).ne'] at hb; exact hb
  rw [← Finset.sum_fiberwise_of_maps_to out x]
  apply (Finset.sum_le_sum (s := U) atv).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; apply add_le_add_right
  rw [← Finset.sum_fiberwise_of_maps_to (fun v hv => mem_range.mpr (valid v hv)) (fun v => (A/D (exit v))*high (exit v) v)]
  apply Finset.sum_le_sum; intro i hi
  calc
    _ = ∑ v ∈ U.filter (fun v => exit v = i), (A/D i)*high i v := by apply Finset.sum_congr rfl; intro v hv; rw [(mem_filter.mp hv).2]
    _ = _ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg (hn i)).trans (overscale i (mem_range.mp hi))) (hd i (mem_range.mp hi))

end MatchingPTAS.LoadTransfer
