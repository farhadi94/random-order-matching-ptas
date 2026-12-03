import MatchingPTAS.SamplingPatternVariance
import MatchingPTAS.SamplingEventCount

/-! # Simultaneous errors of the graph's neighbor estimates

The same realized physical clock is used at every queried vertex. A changed label
outside the reference and candidate graphs affects no event. Inside these graphs,
only the geometrically adjacent queries can change, regardless of the signed coefficients.
-/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns
variable {n m : ℕ}

/-- An arbitrary deterministic error predicate applied to the neighbor estimator.
Using different cutoffs or centers at different vertices is allowed. -/
def stageEvent (H J : Finset (Edge n)) (R K : ℕ) (code : Edge n ↪ Fin m)
    (w : ∀ v, NeighborTerm H J v R K → ℚ) (test : Fin n → ℚ → Bool)
    (v : Fin n) (z : Fin m → Option Bool) : Bool :=
  test v (termSum (w v) (tagSupport code) (tagCandidate code) z)

private theorem termSum_unchanged {I : Type*} [Fintype I] (w : I → ℚ) (M : I → Finset (Fin m))
    (j : I → Fin m) (x : Fin m) (z y : Fin m → Option Bool) (agree : ∀ e, e ≠ x → z e = y e)
    (unused : ∀ i, ¬(x ∈ M i ∨ x = j i)) : termSum w M j z = termSum w M j y := by
  apply Finset.sum_congr rfl; intro i _; congr 1
  apply if_congr _ rfl rfl
  have hi (e : Fin m) (h : e ∈ M i ∨ e = j i) : z e = y e := agree e (fun h' => unused i (h' ▸ h))
  constructor <;> intro h
  · exact ⟨fun e he => (hi e (Or.inl he)).symm.trans (h.1 e he), fun e he => (hi e (Or.inr (by simpa using he))).symm.trans (h.2 e he)⟩
  · exact ⟨fun e he => (hi e (Or.inl he)).trans (h.1 e he), fun e he => (hi e (Or.inr (by simpa using he))).trans (h.2 e he)⟩

/-- A changed score witnesses a physical label of an actual tagged term. -/
private theorem changed_witness (H J : Finset (Edge n)) (R K : ℕ) (code : Edge n ↪ Fin m)
    (w : ∀ v, NeighborTerm H J v R K → ℚ) (test : Fin n → ℚ → Bool) (v : Fin n)
    (x : Fin m) (z y : Fin m → Option Bool) (agree : ∀ e, e ≠ x → z e = y e)
    (changed : stageEvent H J R K code w test v z ≠ stageEvent H J R K code w test v y) :
    ∃ e ∈ H ∪ J, code e = x ∧ (chargedTerms H J v R K e).Nonempty := by
  classical
  have he : ∃ i : NeighborTerm H J v R K, x ∈ tagSupport code i ∨ x = tagCandidate code i := by
    by_contra! hn; apply changed; unfold stageEvent; congr 1
    exact termSum_unchanged _ _ _ x _ _ agree (fun i h => h.elim (hn i).1 (hn i).2)
  obtain ⟨i, hi⟩ := he
  have ht := i.property
  obtain ⟨j, hj, him⟩ := mem_biUnion.mp ht
  obtain ⟨S, hS, eq⟩ := mem_image.mp him
  have hfirst : j = i.val.1 := congrArg Prod.fst eq
  have hsecond : S = i.val.2 := congrArg Prod.snd eq
  rcases hi with hi | hi
  · obtain ⟨e, he, hcode⟩ := mem_map.mp hi
    have hs := hsecond.symm ▸ he
    have hview := mem_powerset.mp (mem_filter.mp hS).1 hs
    exact ⟨e, mem_union_left _ (mem_filter.mp hview).1, hcode, i.val, mem_filter.mpr ⟨i.property, Or.inr he⟩⟩
  · exact ⟨i.val.1, mem_union_right _ (hfirst ▸ (mem_filter.mp hj).1), hi.symm, i.val, mem_filter.mpr ⟨i.property, Or.inl rfl⟩⟩

/-- The number of changed events under resampling an encoded edge label is zero
outside the physical graph and at most `2+B*D` inside it. -/
theorem stageEvent_locality (H J : Finset (Edge n)) (R K B D : ℕ)
    (hB : ∀ v, (ball H v R).card ≤ B) (hD : ∀ v, (neighbors J v).card ≤ D)
    (code : Edge n ↪ Fin m) (w : ∀ v, NeighborTerm H J v R K → ℚ) (test : Fin n → ℚ → Bool)
    (x : Fin m) (z y : Fin m → Option Bool) (agree : ∀ e, e ≠ x → z e = y e) :
    (univ.filter (fun v => stageEvent H J R K code w test v z ≠ stageEvent H J R K code w test v y)).card ≤
      (if x ∈ (H ∪ J).map code then 2+B*D else 0) := by
  classical
  by_cases hx : x ∈ (H ∪ J).map code
  · obtain ⟨e, _, hcode⟩ := mem_map.mp hx
    rw [if_pos hx]; apply le_trans _ (affected_estimates_card H J R K B D hB hD e)
    apply Finset.card_le_card; intro v hv
    obtain ⟨e', _, he', hhit⟩ := changed_witness H J R K code w test v x z y agree (mem_filter.mp hv).2
    obtain rfl := code.injective (he'.trans hcode.symm)
    exact mem_filter.mpr ⟨mem_univ _, hhit⟩
  · rw [if_neg hx, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv; obtain ⟨e, he, hcode, _⟩ := changed_witness H J R K code w test v x z y agree (mem_filter.mp hv).2
    exact hx (mem_map.mpr ⟨e, he, hcode⟩)

/-- High-confidence aggregate error with denominator based on the physical graph,
not the size of the ambient coding universe or the number of vertices. Marginal
error probabilities can be taken from `neighbor_estimator_tail`. -/
theorem stageEvent_total (H J : Finset (Edge n)) (R K B D : ℕ)
    (hB : ∀ v, (ball H v R).card ≤ B) (hD : ∀ v, (neighbors J v).card ≤ D)
    (code : Edge n ↪ Fin m) (w : ∀ v, NeighborTerm H J v R K → ℚ) (test : Fin n → ℚ → Bool)
    (μ : Fin m → PMF (Option Bool)) (weight : Fin n → ℝ) (W : ℝ) (hw : ∀ v, 0 ≤ weight v ∧ weight v ≤ W)
    (ρ : Fin n → ℝ) (rare : ∀ v, productMean μ (fun z => if stageEvent H J R K code w test v z then 1 else 0) ≤ ρ v)
    (u : ℝ) (hu : 0 ≤ u) (hW : 0 < W) (hgraph : 0 < (H ∪ J).card) :
    productMean μ (fun z => if (∑ v, weight v * ρ v)+u ≤ eventWeight weight (stageEvent H J R K code w test) z then 1 else 0) ≤
      Real.exp (-2*u^2/((H ∪ J).card * (((2+B*D : ℕ):ℝ)*W)^2)) := by
  classical
  let L (x : Fin m) : ℕ := if x ∈ (H ∪ J).map code then 2+B*D else 0
  have hsum : (∑ x : Fin m, ((L x : ℝ)*W)^2) = (H ∪ J).card * (((2+B*D : ℕ):ℝ)*W)^2 := by
    have eq (x : Fin m) : ((L x : ℝ)*W)^2 = if x ∈ (H ∪ J).map code then (((2+B*D : ℕ):ℝ)*W)^2 else 0 := by
      by_cases h : x ∈ (H ∪ J).map code
      · simp only [L, if_pos h]
      · simp only [L, if_neg h, Nat.cast_zero, zero_mul, zero_pow (by decide : 2 ≠ 0)]
    simp_rw [eq]; rw [← Finset.sum_filter]
    have hset : (univ.filter fun x => x ∈ (H ∪ J).map code) = (H ∪ J).map code := by ext; simp only [mem_filter, mem_univ, true_and]
    rw [hset, Finset.sum_const, nsmul_eq_mul, Finset.card_map]
  have Hh := exceptional_weight_tail μ weight _ W hW.le hw L
    (stageEvent_locality H J R K B D hB hD code w test) ρ rare u hu (by rw [hsum]; positivity)
  simpa only [hsum] using Hh

end MatchingPTAS.Concentration
