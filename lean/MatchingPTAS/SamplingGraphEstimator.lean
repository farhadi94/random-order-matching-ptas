import MatchingPTAS.SamplingPatternVariance

/-! # A closed one-vertex tail on the degree-capped original graphs

The independent coordinates are categorical original labels. The radius, support
size, coefficient bound, exact sampling rates and the physical graph degrees
explicitly bound the error probability around the unsampled signed target value.
-/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns Real

/-- A deterministic positive upper bound on squared coordinate sensitivity suffices,
including when all actual sensitivities vanish. -/
theorem bounded_differences_abs_budget {A : Type*} [Fintype A] [Nonempty A] {m : ℕ}
    (μ : Fin m → PMF A) (f : (Fin m → A) → ℝ) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : BoundedDifferences c f) (u V : ℝ) (hu : 0 ≤ u) (hV : 0 < V) (hcap : ∑ i, (c i)^2 ≤ V) :
    productMean μ (fun z => if u ≤ |f z - productMean μ f| then 1 else 0) ≤ 2*exp (-2*u^2/V) := by
  let t := 4*u/V
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let m0 := productMean μ f
  have aux (s : ℝ) : productMean μ (fun z => exp (s*(f z-m0))) ≤ exp (V*s^2/8) :=
    (bounded_differences_mgf μ f c hc h s).trans (exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hcap) (sq_nonneg s)]))
  have hpoint (z : Fin m → A) : (if u ≤ |f z - m0| then (1:ℝ) else 0) ≤
      exp (-t*u)*(exp (t*(f z-m0)) + exp (-t*(f z-m0))) := by
    split
    · rename_i hzu; rw [mul_add]
      rcases le_abs'.mp hzu with h' | h'
      · have hl : 1 ≤ exp (-t*u)*exp (-t*(f z-m0)) := by rw [← exp_add, one_le_exp_iff]; nlinarith [mul_nonneg ht (sub_nonneg.mpr h')]
        linarith [mul_nonneg (exp_nonneg (-t*u)) (exp_nonneg (t*(f z-m0)))]
      · have hl : 1 ≤ exp (-t*u)*exp (t*(f z-m0)) := by rw [← exp_add, one_le_exp_iff]; nlinarith [mul_nonneg ht (sub_nonneg.mpr h')]
        linarith [mul_nonneg (exp_nonneg (-t*u)) (exp_nonneg (-t*(f z-m0)))]
    · positivity
  calc
    _ ≤ _ := product_mono μ hpoint
    _ = _ := product_scale μ _ _
    _ = _ := congrArg (exp (-t*u) * ·) (product_add μ _ _)
    _ ≤ exp (-t*u)*(exp (V*t^2/8)+exp (V*(-t)^2/8)) := mul_le_mul_of_nonneg_left (add_le_add (aux t) (aux (-t))) (exp_nonneg _)
    _ = 2*(exp (-t*u)*exp (V*t^2/8)) := by rw [neg_sq]; ring
    _ = _ := by rw [← exp_add]; congr 2; dsimp [t]; field_simp [hV.ne']; ring

variable {n m : ℕ}

private theorem tag_mem {H J : Finset (Edge n)} {v : Fin n} {R K : ℕ} (i : NeighborTerm H J v R K) :
    i.val.1 ∈ J ∧ i.val.2 ⊆ H ∧ i.val.2.card ≤ K := by
  classical
  obtain ⟨j, hj, him⟩ := mem_biUnion.mp i.property
  obtain ⟨S, hS, heq⟩ := mem_image.mp him
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  change j = i.val.1 at h1; change S = i.val.2 at h2
  obtain ⟨hs, hk⟩ := mem_filter.mp hS
  refine ⟨h1 ▸ (mem_filter.mp hj).1, ?_, h2 ▸ hk⟩
  intro e he; exact (mem_filter.mp ((mem_powerset.mp hs) (h2.symm ▸ he))).1

/-- The complete high-degree-scale per-vertex error bound. No positive lower bound
on an actual coefficient or on the variance of the estimator is required. -/
theorem bounded_graph_estimator_tail (H J : Finset (Edge n)) (disjoint : Disjoint H J)
    (v : Fin n) (R K B Vb D : ℕ) (hB : ∀ w, (ball H w R).card ≤ B) (hV : ∀ w, (view H w R).card ≤ Vb)
    (hD : (incident J v).card ≤ D) (hDpos : 0 < D) (code : Edge n ↪ Fin m)
    (a b C : ℚ) (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 1) (hC : 0 < C)
    (coef : NeighborTerm H J v R K → ℚ) (abscoef : ∀ i, |coef i| ≤ C) (u : ℚ) (hu : 0 ≤ u) :
    let w (i : NeighborTerm H J v R K) := coef i / (a^((tagSupport code i).card)*b)
    let V := ((D*(1+Vb) : ℕ):ℝ)*((((1+B)*((K+1)*(1+Vb)^K) : ℕ):ℝ)*(C:ℝ)/((a:ℝ)^K*(b:ℝ)))^2
    productMean (fun _ : Fin m => phaseLaw a b ha.le hb.le hab)
      (fun z => if u ≤ |termSum w (tagSupport code) (tagCandidate code) z - ∑ i, coef i| then 1 else 0) ≤ 2*exp (-2*(u:ℝ)^2/V) := by
  dsimp only
  let w (i : NeighborTerm H J v R K) := coef i / (a^((tagSupport code i).card)*b)
  let V := ((D*(1+Vb) : ℕ):ℝ)*((((1+B)*((K+1)*(1+Vb)^K) : ℕ):ℝ)*(C:ℝ)/((a:ℝ)^K*(b:ℝ)))^2
  let μ := phaseLaw a b ha.le hb.le hab
  have hrole (i : NeighborTerm H J v R K) : tagCandidate code i ∉ tagSupport code i := by
    intro h; obtain ⟨e, he, heq⟩ := mem_map.mp h
    have hx : e = i.val.1 := code.injective heq
    exact Finset.disjoint_left.mp disjoint ((tag_mem i).2.1 he) (hx.symm ▸ (tag_mem i).1)
  have hmean : productMean (fun _ : Fin m => μ) (fun z => (termSum w (tagSupport code) (tagCandidate code) z : ℝ)) = ((∑ i, coef i : ℚ):ℝ) := by
    rw [phaseLaw_mean]; exact congrArg (fun x : ℚ => (x:ℝ)) (Sampling.neighbor_estimator_unbiased a b ha hb hab _ _ hrole coef)
  have hw (i : NeighborTerm H J v R K) : |(w i : ℝ)| ≤ (C:ℝ)/((a:ℝ)^K*b) := by
    have hk : (tagSupport code i).card ≤ K := by simpa [tagSupport] using (tag_mem i).2.2
    have hden := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le (by linarith : a ≤ 1) hk) hb.le
    have hq : |w i| ≤ C/(a^K*b) := by
      simp only [w, abs_div, abs_of_pos (mul_pos (pow_pos ha _) hb)]
      exact div_le_div₀ (by linarith) (abscoef i) (mul_pos (pow_pos ha _) hb) hden
    exact_mod_cast hq
  have hW : 0 ≤ (C:ℝ)/((a:ℝ)^K*b) := by positivity
  have hcap := physical_influence_budget H J v R K B Vb D hB hV hD code w _ hW hw
  have bound : (∑ e, (influence w (tagSupport code) (tagCandidate code) e)^2) ≤ V := by convert hcap using 1; dsimp [V]; ring
  have pos : 0 < V := by dsimp [V]; positivity
  have hi (e : Fin m) : 0 ≤ influence w (tagSupport code) (tagCandidate code) e := Finset.sum_nonneg fun _ _ => by split <;> positivity
  have hh := bounded_differences_abs_budget (fun _ : Fin m => μ) _ _ hi (term_differences w _ _) (u:ℝ) V (by exact_mod_cast hu) pos bound
  rw [hmean] at hh
  convert hh using 2; funext z; apply if_congr _ rfl rfl; norm_cast

end MatchingPTAS.Concentration
