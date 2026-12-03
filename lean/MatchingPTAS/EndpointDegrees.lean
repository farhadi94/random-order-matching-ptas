import MatchingPTAS.EndpointSample

/-! Moments of original degrees after endpoint deletion and a union bound for surviving hubs. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open Finset Concentration
open scoped NNReal

variable {n m : ℕ}

private def reference (e : Fin m → Edge n) : Finset (Edge n) := univ.image e

private theorem positive_degree_covered (e : Fin m → Edge n) (v : Fin n)
    (h : (incidentLabels e v).card ≠ 0) : v ∈ coveredVertices (reference e) := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  exact mem_coveredVertices.mpr ⟨e i, Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩,
    (Finset.mem_filter.mp hi).2⟩

/-- At most 2m vertices can contribute a nonzero original degree. This keeps the
expectation on the matching-number scale when the reference graph is sparse. -/
theorem moment_bound (e : Fin m → Edge n) (q C : ℝ) (hC : 0 ≤ C)
    (f : ℕ → ℝ) (h0 : f 0 = 0) (h : ∀ k, 0 < k → f k*q^k ≤ C) :
    (∑ v, f (incidentLabels e v).card * q^(incidentLabels e v).card) ≤ 2*m*C := by
  let cover := coveredVertices (reference e)
  have bound (v : Fin n) : f (incidentLabels e v).card * q^(incidentLabels e v).card ≤
      if v ∈ cover then C else 0 := by
    by_cases hd : (incidentLabels e v).card = 0
    · simp only [hd, h0, zero_mul]
      split <;> linarith
    · rw [if_pos (positive_degree_covered e v hd)]
      exact h _ (Nat.pos_of_ne_zero hd)
  have hc : cover.card ≤ 2*m := calc
    _ ≤ 2*(reference e).card := card_coveredVertices_le _
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa [reference] using
      (Finset.card_image_le (f := e) (s := Finset.univ)))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => bound v)
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hC)

/-- Probability that any vertex with original degree at least D survives.
The sampled edge indicators are independent; survival of different vertices can
be correlated. -/
theorem hub_tail (edge : Fin m → Edge n) (p : ℝ≥0) (hp : p ≤ 1) (D : ℕ) :
    productMean (fun _ : Fin m => sampleCoin p hp) (fun z =>
      if ∃ v, D ≤ (incidentLabels edge v).card ∧ survives edge v z = true then 1 else 0) ≤
      n*(1-(p:ℝ))^D := by
  classical
  let μ := fun _ : Fin m => sampleCoin p hp
  let rare := fun (v : Fin n) (z : Fin m → Bool) =>
    if D ≤ (incidentLabels edge v).card ∧ survives edge v z = true then (1:ℝ) else 0
  have nonneg (v) (z) : 0 ≤ rare v z := by unfold rare; split <;> norm_num
  have union (z) : (if ∃ v, D ≤ (incidentLabels edge v).card ∧ survives edge v z = true
      then (1:ℝ) else 0) ≤ ∑ v, rare v z := by
    split
    · rename_i hex
      obtain ⟨v,hv⟩ := hex
      calc
        _ = rare v z := (if_pos hv).symm
        _ ≤ _ := Finset.single_le_sum (fun u _ => nonneg u z) (Finset.mem_univ v)
    · exact Finset.sum_nonneg (fun v _ => nonneg v z)
  have hpr : (p:ℝ) ≤ 1 := by exact_mod_cast hp
  have per (v : Fin n) : productMean μ (rare v) ≤ (1-(p:ℝ))^D := by
    by_cases hv : D ≤ (incidentLabels edge v).card
    · have eq : rare v = fun z => if survives edge v z then (1:ℝ) else 0 := by
        funext z; simp [rare,hv]
      rw [eq, show μ = _ from rfl, survival_probability]
      exact pow_le_pow_of_le_one (by linarith) (by have := p.property; linarith) hv
    · have eq : rare v = fun _ => (0:ℝ) := by funext z; simp [rare,hv]
      have hzero : productMean μ (fun _ => (0:ℝ)) = 0 := by
        simpa using product_scale μ 0 (fun _ => (1:ℝ))
      rw [eq, hzero]
      exact pow_nonneg (by linarith) _
  have hs := (product_mono μ union).trans (le_of_eq (product_sum μ rare))
  exact hs.trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => per v))

/-- Explicit two-term failure bound for degree moments of surviving vertices. The
large-degrees event is added by a union bound after calculating the bounded
differences term under the original independent draws. -/
theorem degree_moment_tail (e : Fin m → Edge n) (p : ℝ≥0) (hp : p ≤ 1)
    (f : ℕ → ℝ) (K : ℕ) (C W t : ℝ) (hm : 0 < m) (hW : 0 < W) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hf : ∀ k, 0 ≤ f k) (hf0 : f 0 = 0)
    (cap : ∀ k ≤ K, f k ≤ W)
    (supremum : ∀ k, 0 < k → f k*(1-(p:ℝ))^k ≤ C) :
    productMean (fun _ : Fin m => sampleCoin p hp) (fun z =>
      if 2*m*C+t ≤ eventWeight (fun v => f (incidentLabels e v).card) (survives e) z
      then 1 else 0) ≤ Real.exp (-2*t^2/(m*(2*W)^2)) + n*(1-(p:ℝ))^(K+1) := by
  classical
  let μ := fun _ : Fin m => sampleCoin p hp
  let deg := fun v => (incidentLabels e v).card
  let clip := fun k => if k ≤ K then f k else 0
  let w := fun v => clip (deg v)
  let expected := ∑ v, w v*(1-(p:ℝ))^(deg v)
  have hc0 : clip 0 = 0 := by simp [clip,hf0]
  have hsum : expected ≤ 2*m*C := by
    apply moment_bound e _ _ hC clip hc0
    intro k hk
    by_cases hs : k ≤ K
    · simpa [clip,hs] using supremum k hk
    · simpa [clip,hs] using hC
  have hw (v) : 0 ≤ w v ∧ w v ≤ W := by
    dsimp [w,clip]; split
    · rename_i hh; exact ⟨hf _, cap _ hh⟩
    · exact ⟨le_refl _, hW.le⟩
  let high := fun z => ∃ v, K+1 ≤ deg v ∧ survives e v z = true
  let above := fun z => expected+t ≤ eventWeight w (survives e) z
  have det (z) :
      (if 2*m*C+t ≤ eventWeight (fun v => f (deg v)) (survives e) z then (1:ℝ) else 0) ≤
      (if above z then 1 else 0) + (if high z then 1 else 0) := by
    by_cases hh : high z
    · simp only [hh,if_true]; split <;> split <;> norm_num
    · have heq : eventWeight (fun v => f (deg v)) (survives e) z = eventWeight w (survives e) z := by
        unfold eventWeight
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : survives e v z = true
        · have hsmall : deg v ≤ K := by
            by_contra! hn
            exact hh ⟨v,by omega,hv⟩
          simp [w,clip,hsmall]
        · simp [hv]
      rw [heq, if_neg hh, add_zero]
      split <;> split <;> try norm_num
      rename_i h1 h2
      exact False.elim (h2 (show above z by dsimp [above]; linarith only [hsum, h1]))
  have union := product_mono μ det
  have addMean (u v : (Fin m → Bool) → ℝ) :
      productMean μ (fun z => u z+v z) = productMean μ u+productMean μ v := by
    have h := product_sum (I := Bool) μ (fun b z => if b then u z else v z)
    simpa using h
  rw [addMean] at union
  exact union.trans (add_le_add (survival_weight_tail e p hp w W t hm hW ht hw) (hub_tail e p hp _))

end MatchingPTAS.EndpointSample
