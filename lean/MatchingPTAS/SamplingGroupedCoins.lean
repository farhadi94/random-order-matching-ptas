import MatchingPTAS.SamplingConcentration

/-! # The joint law after grouping physical acceptance coins

Only the owner of an edge decides its acceptance. Independent Boolean vectors for
the different owners realize precisely the original product law on edge labels, so
the expectation bound and the concentration bound concern the same random graph.
-/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset
variable {E : Type*} [Fintype E] [DecidableEq E]

def maskMass (p : E → ℚ) (z : E → Bool) : ℚ := ∏ e, Sampling.coin (p e) (z e)

omit [DecidableEq E] in
private theorem mass_nonneg (p : E → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (z : E → Bool) :
    0 ≤ maskMass p z := by
  apply Finset.prod_nonneg; intro e _; unfold Sampling.coin; split <;> linarith [(hp e).1, (hp e).2]

/-- The physical `p`-biased Bernoulli product, as a finite probability mass function. -/
def coinLaw (p : E → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) : PMF (E → Bool) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (maskMass p z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => by exact_mod_cast mass_nonneg p hp z)]
    have h : (∑ z, maskMass p z) = 1 := by simpa [Sampling.mean, maskMass] using Sampling.mean_one p
    norm_cast; simp [h])

/-- The physical archive computations use exactly these rational expectation weights. -/
theorem oneMean_coinLaw (p : E → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (f : (E → Bool) → ℚ) :
    oneMean (coinLaw p hp) (fun z => (f z : ℝ)) = (Sampling.mean p f : ℝ) := by
  unfold oneMean Sampling.mean
  push_cast; apply Finset.sum_congr rfl; intro z _
  rw [show ((coinLaw p hp) z).toReal = (maskMass p z : ℝ) by
    change (ENNReal.ofReal (maskMass p z)).toReal = _
    exact ENNReal.toReal_ofReal (by exact_mod_cast mass_nonneg p hp z)]
  simp [maskMass]

private theorem coinLaw_test (p : E → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (g : E → Bool → ℚ) :
    oneMean (coinLaw p hp) (fun z => ((∏ e, g e (z e) : ℚ) : ℝ)) =
      ((∏ e, ∑ b : Bool, Sampling.coin (p e) b * g e b : ℚ) : ℝ) := by
  rw [oneMean_coinLaw, Sampling.mean_product]

/-- Selecting exactly one cell per physical edge from the independent group vectors
preserves its entire product law, even when many edges have the same owner. -/
theorem grouped_coins_mean {k : ℕ} (owner : E → Fin k) (p : E → ℚ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (f : (E → Bool) → ℚ) :
    productMean (fun _ : Fin k => coinLaw p hp) (fun z => (f (fun e => z (owner e) e) : ℝ)) =
      (Sampling.mean p f : ℝ) := by
  classical
  let μ := coinLaw p hp
  let cell (g : E → Bool → ℚ) (i : Fin k) (z : E → Bool) : ℚ :=
    ∏ e, if owner e = i then g e (z e) else 1
  have split_prod (a : E → ℚ) : (∏ i, ∏ e, if owner e = i then a e else 1) = ∏ e, a e := by
    simpa only [Finset.prod_filter] using Finset.prod_fiberwise (Finset.univ : Finset E) owner a
  have split_test (g : E → Bool → ℚ) (z : Fin k → E → Bool) :
      (∏ e, g e (z (owner e) e)) = ∏ i, cell g i (z i) := by
    rw [← split_prod (fun e => g e (z (owner e) e))]
    apply Finset.prod_congr rfl; intro i _; apply Finset.prod_congr rfl; intro e _
    by_cases hi : owner e = i <;> simp [hi]
  have group_test (g : E → Bool → ℚ) :
      productMean (fun _ : Fin k => μ) (fun z => ((∏ e, g e (z (owner e) e) : ℚ) : ℝ)) =
      (Sampling.mean p (fun z => ∏ e, g e (z e)) : ℝ) := by
    simp_rw [split_test g, Rat.cast_prod]
    rw [product_test (fun _ : Fin k => μ) (fun i z => (cell g i z : ℝ))]
    have marg (i : Fin k) : oneMean μ (fun z => (cell g i z : ℝ)) =
        ((∏ e, if owner e = i then ∑ b : Bool, Sampling.coin (p e) b * g e b else 1 : ℚ) : ℝ) := by
      rw [show (fun z => (cell g i z : ℝ)) = (fun z => ((∏ e, (fun w b => if owner w = i then g w b else 1) e (z e) : ℚ) : ℝ)) from rfl,
        coinLaw_test p hp (fun e b => if owner e = i then g e b else 1)]
      congr 1; apply Finset.prod_congr rfl; intro e _; by_cases he : owner e = i <;> simp [he, Sampling.coin]
    simp_rw [marg]; rw [← Rat.cast_prod, split_prod, Sampling.mean_product]
  let atom (z : E → Bool) (e : E) (b : Bool) : ℚ := if b = z e then 1 else 0
  have expand (y : E → Bool) : f y = ∑ z : E → Bool, f z * ∏ e, atom z e (y e) := by
    have a (z : E → Bool) : (∏ e, atom z e (y e)) = if y = z then 1 else 0 := by
      unfold atom; rw [Fintype.prod_boole (M₀ := ℚ) (p := fun e => y e = z e)]; exact if_congr funext_iff.symm rfl rfl
    simp only [a]; simp
  conv_lhs => enter [2, z]; rw [expand]
  conv_rhs => enter [1, 2]; change fun z => f z; ext z; rw [expand]
  simp_rw [Rat.cast_sum, Rat.cast_mul, product_sum, product_scale, Sampling.mean_sum, Sampling.mean_scale]
  push_cast
  apply Finset.sum_congr rfl; intro z _; apply congrArg ((f z : ℝ) * ·)
  simpa only [Rat.cast_prod] using group_test (atom z)

private theorem mean_mask (p : E → ℚ) (S : Finset E) (hz : ∀ e ∉ S, p e = 0) (f : (E → Bool) → ℚ) :
    Sampling.mean p (fun z => f (fun e => if e ∈ S then z e else false)) = Sampling.mean p f := by
  apply Finset.sum_congr rfl; intro z _
  by_cases h : ∀ e ∉ S, z e = false
  · have ht : (fun e => if e ∈ S then z e else false) = z := by
      funext e; by_cases he : e ∈ S <;> simp [he, h]
    simp only [ht]
  · push Not at h; obtain ⟨e, he, hb⟩ := h
    have hzero : Sampling.coin (p e) (z e) = 0 := by simp [Sampling.coin, hz e he, Bool.eq_true_of_not_eq_false hb]
    rw [Finset.prod_eq_zero (Finset.mem_univ e) hzero]; simp

/-- Sharp one-sided rank concentration under the *same* rational physical-edge law
as the conditional suffix expectation. All probabilities outside `S` are zero. -/
theorem archive_original_tail {n k : ℕ} (S : Finset (Edge n)) (owner : Edge n → Fin k)
    (cover : Fin k → Fin n) (hcover : ∀ e ∈ S, e.Incident (cover (owner e)))
    (p : Edge n → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (hz : ∀ e ∉ S, p e = 0)
    (hk : 0 < k) (u : ℚ) (hu : 0 ≤ u) :
    ((Sampling.mean p (fun z => if Sampling.archiveRank z ≤ Sampling.mean p Sampling.archiveRank - u then 1 else 0) : ℚ) : ℝ) ≤
      Real.exp (-2*(u:ℝ)^2/k) := by
  let μ := coinLaw p hp
  have law (f : (Edge n → Bool) → ℚ) :
      productMean (fun _ : Fin k => μ) (fun z => (f (decodeGroup S owner z) : ℝ)) = (Sampling.mean p f : ℝ) := by
    rw [← mean_mask p S hz f]
    exact grouped_coins_mean owner p hp (fun z => f (fun e => if e ∈ S then z e else false))
  have hr : productMean (fun _ : Fin k => μ) (groupRank S owner) = (Sampling.mean p Sampling.archiveRank : ℝ) := law _
  have h := archive_group_tail S owner cover hcover (fun _ => μ) hk (u:ℝ) (by exact_mod_cast hu)
  rw [hr] at h
  rw [← law (fun z => if Sampling.archiveRank z ≤ Sampling.mean p Sampling.archiveRank - u then 1 else 0)]
  convert h using 2; funext z; simp [groupRank, ← Rat.cast_sub]; split_ifs <;> norm_num

/-- The manuscript's `1/33` suffix capture bound with the lower tail, in a single law. -/
theorem suffix_rank_capture {n k : ℕ} (S : Finset (Edge n)) (owner : Edge n → Fin k)
    (cover : Fin k → Fin n) (hcover : ∀ e ∈ S, e.Incident (cover (owner e)))
    (p x : Edge n → ℚ) (hx : ∀ e, 0 ≤ x e)
    (hload : ∀ v, Sampling.load Edge.lo Edge.hi x v ≤ 2) (hp : ∀ e, x e/8 ≤ p e ∧ p e ≤ 1)
    (hz : ∀ e ∉ S, p e = 0) (M : Finset (Edge n)) (hM : IsMatching M) (hc : ∀ e ∈ M, p e = 1)
    (q err : ℚ) (hm : q-err ≤ 2 * ∑ e, x e) (hk : 0 < k) (u : ℚ) (hu : 0 ≤ u) :
    ((Sampling.mean p (fun z => if Sampling.archiveRank z ≤ (M.card+q-err)/33 - u then 1 else 0) : ℚ) : ℝ) ≤
      Real.exp (-2*(u:ℝ)^2/k) := by
  have hb := Sampling.suffix_expected_rank p x hx hload hp M hM hc q err hm
  have hprob (e) : 0 ≤ p e ∧ p e ≤ 1 := ⟨by linarith [(hp e).1, hx e], (hp e).2⟩
  apply le_trans _ (archive_original_tail S owner cover hcover p hprob hz hk u hu)
  apply Rat.cast_le.mpr; apply Sampling.mean_mono _ hprob
  intro z; split_ifs <;> linarith

end MatchingPTAS.Concentration
