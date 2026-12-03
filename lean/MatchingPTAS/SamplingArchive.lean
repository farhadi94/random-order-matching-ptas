import MatchingPTAS.SamplingIsolation
import MatchingPTAS.Model
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp

/-! # Thinning the retained graph

The retention coins and the auxiliary thinning coins are separate independent
product samples on physical edge labels. The lower bound is stated for the project’s
offline unweighted optimum of the retained edge set, without access to the thinning coins.
-/

namespace MatchingPTAS.Sampling
open Finset
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem mean_sum {I : Type*} [Fintype I] (p : E → ℚ) (g : I → (E → Bool) → ℚ) :
    mean p (fun ω => ∑ i, g i ω) = ∑ i, mean p (g i) := by
  simp only [mean, Finset.mul_sum]; exact Finset.sum_comm

theorem mean_scale (p : E → ℚ) (a : ℚ) (g : (E → Bool) → ℚ) :
    mean p (fun ω => a * g ω) = a * mean p g := by
  unfold mean; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring

theorem mean_mono (p : E → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    {f g : (E → Bool) → ℚ} (h : ∀ ω, f ω ≤ g ω) : mean p f ≤ mean p g := by
  apply Finset.sum_le_sum; intro ω _; apply mul_le_mul_of_nonneg_left (h ω)
  apply Finset.prod_nonneg; intro e _; unfold coin; split <;> linarith [(hp e).1, (hp e).2]

theorem mean_const (p : E → ℚ) (a : ℚ) : mean p (fun _ => a) = a := by
  simpa [mean_one] using mean_scale p a (fun _ => 1)

/-- All product test functions have the law of independently thinned Bernoulli marks. -/
theorem thin_product (p t : E → ℚ) (g : E → Bool → ℚ) :
    mean p (fun ω => mean t (fun τ => ∏ e, g e (ω e && τ e))) =
      mean (fun e => p e * t e) (fun σ => ∏ e, g e (σ e)) := by
  have h (ω : E → Bool) := mean_product t (fun e b => g e (ω e && b))
  simp_rw [h]
  rw [mean_product p (fun e a => ∑ b : Bool, coin (t e) b * g e (a && b)), mean_product]
  apply Finset.prod_congr rfl; intro e _; simp [coin]; ring

omit [DecidableEq E] in
private theorem coordinates_eq (σ ω : E → Bool) :
    (∏ e, if σ e = ω e then (1 : ℚ) else 0) = if σ = ω then 1 else 0 := by
  rw [Fintype.prod_boole (M₀ := ℚ) (p := fun e => σ e = ω e)]
  exact if_congr funext_iff.symm rfl rfl

/-- Taking an independent subset with coordinatewise acceptance `t` transforms the
full product law `p` into the product law `p*t`, for every observable. -/
theorem thin_mean (p t : E → ℚ) (f : (E → Bool) → ℚ) :
    mean p (fun ω => mean t (fun τ => f (fun e => ω e && τ e))) =
      mean (fun e => p e*t e) f := by
  have expand (σ : E → Bool) : f σ = ∑ z : E → Bool, f z * ∏ e, if σ e = z e then 1 else 0 := by
    simp only [coordinates_eq]; simp
  conv_lhs => enter [2, ω, 2, τ]; rw [expand]
  conv_rhs => enter [2]; change fun σ => f σ; ext σ; rw [expand]
  simp_rw [mean_sum, mean_scale]
  exact Finset.sum_congr rfl (fun z _ => congrArg (f z * ·) (thin_product p t (fun e b => if b = z e then 1 else 0)))

section Physical
variable {n : ℕ}

def selected (ω : Edge n → Bool) : Finset (Edge n) := Finset.univ.filter fun e => ω e = true

noncomputable def archiveRank (ω : Edge n → Bool) : ℚ := optimumWeight (selected ω) (fun _ => 1)

private theorem feasible_isolated (ω τ : Edge n → Bool) :
    Feasible (selected ω) (Finset.univ.filter fun e =>
      isolated e (conflicts Edge.lo Edge.hi e) (fun f => ω f && τ f)) := by
  constructor
  · intro e he
    have h := (Finset.mem_filter.mp he).2.1
    simp [selected]; exact (Bool.and_eq_true_iff.mp h).1
  · intro v e he f hf hev hfv
    by_contra hne
    have h := (isolated_pairwise Edge.lo Edge.hi (fun i => ω i && τ i) e f hne
        (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2).2
    apply h
    rcases hev with h₁ | h₁ <;> rcases hfv with h₂ | h₂ <;> simp_all [incident]

private theorem count_isolated_le_archive (ω τ : Edge n → Bool) :
    (∑ e, if isolated e (conflicts Edge.lo Edge.hi e) (fun f => ω f && τ f) then (1 : ℚ) else 0)
      ≤ archiveRank ω := by
  let M := Finset.univ.filter fun e => isolated e (conflicts Edge.lo Edge.hi e) (fun f => ω f && τ f)
  have h := (optimumMatching_spec (selected ω) (fun _ => 1)).2 M (feasible_isolated ω τ)
  rw [unitWeight] at h
  simpa only [Finset.sum_boole, archiveRank, optimumWeight, M] using h

/-- Suffix rounding in the physical graph. If each endpoint has `x`-load at most two
and the retention probability is at least `x/8`, the expected matching number of the
retained graph is at least one sixteenth of the total `x`-mass. -/
theorem expected_archive_rank (p x : Edge n → ℚ) (hx : ∀ f, 0 ≤ x f)
    (hload : ∀ v, load Edge.lo Edge.hi x v ≤ 2)
    (hp : ∀ f, x f/8 ≤ p f ∧ p f ≤ 1) :
    (∑ e, x e)/16 ≤ mean p archiveRank := by
  let t (e : Edge n) := (x e/8) / p e
  have hprob (e : Edge n) : 0 ≤ p e ∧ p e ≤ 1 := ⟨by linarith [(hp e).1, hx e], (hp e).2⟩
  have ht (e : Edge n) : 0 ≤ t e ∧ t e ≤ 1 := by
    by_cases h : p e = 0
    · simp [t, h]
    · have hpos := lt_of_le_of_ne (hprob e).1 (Ne.symm h)
      exact ⟨div_nonneg (by linarith [hx e]) (hprob e).1, (div_le_one hpos).mpr (hp e).1⟩
  have pt (e : Edge n) : p e * t e = x e/8 := by
    by_cases h : p e = 0
    · have hzero : x e = 0 := by have := (hp e).1; linarith [hx e]
      simp [t, hzero]
    · dsimp [t]; field_simp
  let count (σ : Edge n → Bool) : ℚ := ∑ e, if isolated e (conflicts Edge.lo Edge.hi e) σ then 1 else 0
  calc
    (∑ e, x e)/16 ≤ mean (fun e => x e/8) count := expected_matching_from_capped_load _ _ x hx hload
    _ = mean p (fun ω => mean t (fun τ => count (fun e => ω e && τ e))) := by
      rw [thin_mean]; simp_rw [pt]
    _ ≤ mean p archiveRank := by
      apply mean_mono p hprob; intro ω; rw [← mean_const t (archiveRank ω)]
      apply mean_mono t ht; intro τ; exact count_isolated_le_archive ω τ

/-- A fixed comparison matching whose physical edges all have retention probability one
is a second lower bound on the same expected matching number. -/
theorem certain_matching (p : Edge n → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (M : Finset (Edge n)) (hM : IsMatching M) (hc : ∀ e ∈ M, p e = 1) :
    (M.card : ℚ) ≤ mean p archiveRank := by
  rw [← mean_const p (M.card : ℚ)]
  apply Finset.sum_le_sum; intro ω _
  by_cases hs : M ⊆ selected ω
  · apply mul_le_mul_of_nonneg_left
    · simpa only [archiveRank, optimumWeight, unitWeight] using (optimumMatching_spec (selected ω) (fun _ => 1)).2 M ⟨hs, hM⟩
    · apply Finset.prod_nonneg; intro e _; unfold coin; split <;> linarith [(hp e).1, (hp e).2]
  · obtain ⟨e, he, hn⟩ := Finset.not_subset.mp hs
    have hω : ω e = false := by simpa [selected] using hn
    have hzero : coin (p e) (ω e) = 0 := by simp [coin, hc e he, hω]
    rw [Finset.prod_eq_zero (Finset.mem_univ e) hzero]; simp

/-- The complete conditional expectation inequality of the suffix rounding step.
The certain edges need not be disjoint from any auxiliary isolated edges. -/
theorem suffix_expected_rank (p x : Edge n → ℚ) (hx : ∀ f, 0 ≤ x f)
    (hload : ∀ v, load Edge.lo Edge.hi x v ≤ 2) (hp : ∀ f, x f/8 ≤ p f ∧ p f ≤ 1)
    (M : Finset (Edge n)) (hM : IsMatching M) (hc : ∀ e ∈ M, p e = 1)
    (q err : ℚ) (hm : q - err ≤ 2 * ∑ e, x e) :
    (M.card + q - err)/33 ≤ mean p archiveRank := by
  exact one_thirtythird q M.card _ err _ hm (expected_archive_rank p x hx hload hp)
    (certain_matching p (fun e => ⟨by linarith [(hp e).1, hx e], (hp e).2⟩) M hM hc)

/-- Changing the entire acceptance group owned by one cover vertex alters the rank
by at most one. This is the deterministic hypothesis of the bounded-differences step. -/
theorem archiveRank_change_one_vertex (ω τ : Edge n → Bool) (v : Fin n)
    (hagrees : ∀ e, ¬ e.Incident v → ω e = τ e) : archiveRank ω ≤ archiveRank τ + 1 := by
  let M := optimumMatching (selected ω) (fun _ => 1)
  have hM : Feasible (selected ω) M := (optimumMatching_spec _ _).1
  let N := M.filter (fun e => ω e = τ e)
  have hN : Feasible (selected τ) N := by
    refine ⟨?_, hM.2.mono (Finset.filter_subset _ _)⟩
    intro e he
    obtain ⟨hm, heq⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ (Finset.mem_filter.mp (hM.1 hm)).2⟩
  have hcard : M.card ≤ N.card + 1 := by
    by_cases h : ∀ e ∈ M, ω e = τ e
    · have hEq : N = M := Finset.filter_eq_self.mpr h
      simp [hEq]
    · push Not at h
      obtain ⟨e, he, hne⟩ := h
      have hev : e.Incident v := by by_contra hn; exact hne (hagrees e hn)
      have hsub : M.erase e ⊆ N := by
        intro f hf
        obtain ⟨hfe, hfM⟩ := Finset.mem_erase.mp hf
        refine Finset.mem_filter.mpr ⟨hfM, ?_⟩
        apply hagrees; intro hfv; exact hfe (hM.2 v f hfM e he hfv hev)
      have hsize := Finset.card_le_card hsub
      have hsum := Finset.card_erase_add_one he
      omega
  have hbest := (optimumMatching_spec (selected τ) (fun _ => 1)).2 N hN
  rw [unitWeight] at hbest
  change weight (fun _ => 1) M ≤ _
  rw [unitWeight]
  calc
    (M.card : ℚ) ≤ (N.card : ℚ) + 1 := by exact_mod_cast hcard
    _ ≤ _ := add_le_add_left hbest 1

end Physical
end MatchingPTAS.Sampling
