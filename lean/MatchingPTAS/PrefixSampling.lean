import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

/-! The finite uniform-subset moment bound below is adapted from the
project's R7ProbabilityPrefix. Only the fixed-subset results are needed. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace MatchingPTAS.PrefixSampling

/-- Sampling without replacement can only reduce the probability of containing
a fixed set, compared with independent inclusion at the same marginal rate. -/
theorem desc_ratio_le (n k t : ℕ) (hn : 0 < n) (hk : k ≤ n) (ht : t ≤ k) :
    (k.descFactorial t : ℝ) / (n.descFactorial t : ℝ) ≤
      ((k : ℝ)/(n : ℝ))^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have htk : t ≤ k := by omega
    have htn : t < n := by omega
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    have htnR : (t:ℝ) < n := by exact_mod_cast htn
    have hnt : (0:ℝ) < n-t := by linarith
    have htR : (0:ℝ) ≤ t := by positivity
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk
    have hkt : (t:ℝ) ≤ k := by exact_mod_cast htk
    have hf : ((k:ℝ)-t)/(n-t) ≤ (k:ℝ)/n := by
      apply (div_le_div_iff₀ hnt hnR).mpr
      nlinarith
    have hfac : 0 ≤ ((k:ℝ)-t)/(n-t) := div_nonneg (sub_nonneg.mpr hkt) hnt.le
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_sub htk, Nat.cast_sub (by omega : t ≤ n),
      mul_div_mul_comm, pow_succ]
    calc
      _ ≤ (((k:ℝ)-t)/(n-t))*((k:ℝ)/n)^t :=
        mul_le_mul_of_nonneg_left (ih htk) hfac
      _ ≤ ((k:ℝ)/n)^t*((k:ℝ)/n) := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hf
          (pow_nonneg (div_nonneg (by positivity : (0:ℝ) ≤ k) hnR.le) t)

theorem choose_ratio_le (n k t : ℕ) (hn : 0 < n) (hk : k ≤ n) (ht : t ≤ k) :
    ((n-t).choose (k-t) : ℝ)/(n.choose k : ℝ) ≤ ((k:ℝ)/n)^t := by
  have hnt : t ≤ n := ht.trans hk
  have hchoose : (n.choose k : ℝ)*(k.choose t : ℝ) =
      (n.choose t : ℝ)*((n-t).choose (k-t) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := n) ht
  have hc1 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hc2 : (n.choose t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hnt).ne'
  have hfact : (t.factorial:ℝ) ≠ 0 := by positivity
  have heq : ((n-t).choose (k-t) : ℝ)/(n.choose k : ℝ) =
      (k.descFactorial t : ℝ)/(n.descFactorial t : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
    nlinarith [hchoose]
  rw [heq]
  exact desc_ratio_le n k t hn hk ht

variable {α : Type*} [DecidableEq α]

/-- Exact finite-space upper bound for the inclusion probability of any fixed
subset in a uniformly chosen k-subset. -/
theorem subset_probability_le (s t : Finset α) (hst : t ⊆ s)
    (hn : 0 < s.card) (k : ℕ) (hk : k ≤ s.card) :
    (((s.powersetCard k).filter (t ⊆ ·)).card : ℝ) /
      ((s.powersetCard k).card : ℝ) ≤ ((k:ℝ)/s.card)^t.card := by
  by_cases htk : t.card ≤ k
  · rw [Finset.card_filter_powersetCard_subset t s k hst htk,
      Finset.card_powersetCard]
    exact choose_ratio_le s.card k t.card hn hk htk
  · have hempty : (s.powersetCard k).filter (t ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hu, htu⟩ := Finset.mem_filter.mp hu
      have hc := (Finset.mem_powersetCard.mp hu).2
      have hh := Finset.card_le_card htu
      omega
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

def subsetMean (s : Finset α) (k : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ u ∈ s.powersetCard k, f u) / ((s.powersetCard k).card : ℝ)

theorem product_expansion (s : Finset α) (k : ℕ) (z : α → ℝ) :
    subsetMean s k (fun u => ∏ x ∈ u, (z x+1)) =
      ∑ t ∈ s.powerset,
        ((((s.powersetCard k).filter (t ⊆ ·)).card : ℝ) /
          ((s.powersetCard k).card : ℝ)) * ∏ x ∈ t, z x := by
  classical
  have hpow (u : Finset α) (hu : u ∈ s.powersetCard k) :
      u.powerset = s.powerset.filter (· ⊆ u) := by
    ext t
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h => ⟨h.trans (Finset.mem_powersetCard.mp hu).1, h⟩, And.right⟩
  unfold subsetMean
  simp_rw [Finset.prod_add_one]
  have hh : (∑ u ∈ s.powersetCard k, ∑ t ∈ u.powerset, ∏ x ∈ t, z x) =
      ∑ t ∈ s.powerset, ∑ u ∈ s.powersetCard k,
        if t ⊆ u then ∏ x ∈ t, z x else 0 := by
    rw [← Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hpow u hu, Finset.sum_filter]
  rw [hh, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

theorem subset_product_le (s : Finset α) (k : ℕ) (hn : 0 < s.card)
    (hk : k ≤ s.card) (z : α → ℝ) (hz : ∀ x ∈ s, 0 ≤ z x) :
    subsetMean s k (fun u => ∏ x ∈ u, (z x+1)) ≤
      ∏ x ∈ s, (((k:ℝ)/s.card)*z x+1) := by
  rw [product_expansion, Finset.prod_add_one]
  apply Finset.sum_le_sum
  intro t ht
  have hts := Finset.mem_powerset.mp ht
  have hp : 0 ≤ ∏ x ∈ t, z x := Finset.prod_nonneg fun x hx => hz x (hts hx)
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  exact mul_le_mul_of_nonneg_right (subset_probability_le s t hts hn k hk) hp

/-- A moment bound for the actual uniform k-subset sample space. This is the
without-replacement Bernoulli-product bound, proved by inclusion counts. -/
theorem subset_exp_le_product (s : Finset α) (k : ℕ) (hn : 0 < s.card)
    (hk : k ≤ s.card) (r : α → ℝ) (hr : ∀ x ∈ s, 0 ≤ r x)
    (t : ℝ) (ht : 0 ≤ t) :
    subsetMean s k (fun u => Real.exp (t * ∑ x ∈ u, r x)) ≤
      ∏ x ∈ s, (1+((k:ℝ)/s.card)*(Real.exp (t*r x)-1)) := by
  have hleft (u : Finset α) :
      Real.exp (t*∑ x ∈ u, r x) = ∏ x ∈ u, ((Real.exp (t*r x)-1)+1) := by
    simp only [sub_add_cancel]
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hleft]
  simpa only [add_comm] using subset_product_le s k hn hk
    (fun x => Real.exp (t*r x)-1)
    (fun x hx => sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht (hr x hx))))

theorem exp_mass_chord {W t z : ℝ} (hW : 0 < W) (_ht : 0 ≤ t)
    (hz : 0 ≤ z) (hzW : z ≤ W) :
    Real.exp (t*z)-1 ≤ (z/W)*(Real.exp (t*W)-1) := by
  have hr0 : 0 ≤ z/W := div_nonneg hz hW.le
  have hr1 : z/W ≤ 1 := (div_le_one hW).mpr hzW
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (t*W))
    (sub_nonneg.mpr hr1) hr0 (by ring : (1-z/W)+(z/W)=1)
  have he : (1-z/W)*(0:ℝ)+(z/W)*(t*W) = t*z := by field_simp; ring
  simp only [smul_eq_mul, he, Real.exp_zero, mul_one] at hc
  linarith


/-- An event of excessive total *weight*, sampled on a uniform k-subset
of the physical records. Constants use exp(1)−1 < 2. -/
theorem large_loss_bound (s : Finset α) (k : ℕ) (hsize : 0 < s.card) (hk : k ≤ s.card)
    (r : α → ℝ) (W η : ℝ) (hW : 0 < W) (_hη : 0 ≤ η)
    (rBound : ∀ x ∈ s, 0 ≤ r x ∧ r x ≤ W)
    (fraction : (k:ℝ)/s.card ≤ η) :
    subsetMean s k (fun T => if 3*η*(∑ e ∈ s, r e) ≤ ∑ e ∈ T, r e then (1:ℝ) else 0)
      ≤ Real.exp (-(η*(∑ e ∈ s, r e)/W)) := by
  classical
  let V := ∑ e ∈ s, r e
  let p := (k:ℝ)/s.card
  let t := 1/W
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hV : 0 ≤ V := Finset.sum_nonneg (fun e he => (rBound e he).1)
  have e3 : Real.exp 1-1 ≤ 2 := by linarith [Real.exp_one_lt_three]
  have mgf := subset_exp_le_product s k hsize hk r (fun e he => (rBound e he).1) t ht
  have exponent (x) (hx : x ∈ s) : 1+p*(Real.exp (t*r x)-1) ≤ Real.exp (2*η*r x/W) := by
    have chord := exp_mass_chord (t:=t) hW ht (rBound x hx).1 (rBound x hx).2
    have htw : t*W=1 := by dsimp [t]; field_simp
    rw [htw] at chord
    have H := mul_le_mul_of_nonneg_left e3 (div_nonneg (rBound x hx).1 hW.le)
    have h₁ := mul_le_mul_of_nonneg_left (chord.trans H) hp
    have h₂ := mul_le_mul_of_nonneg_right fraction (show 0 ≤ r x/W*2 by exact mul_nonneg (div_nonneg (rBound x hx).1 hW.le) (by norm_num))
    change p* _ ≤ _ at h₂
    apply le_trans _ (Real.add_one_le_exp _)
    have heq : η*(r x/W*2) = 2*η*r x/W := by ring
    rw [heq] at h₂
    linarith only [h₁,h₂]
  have prodBound : (∏ x ∈ s, (1+p*(Real.exp (t*r x)-1))) ≤ Real.exp (2*η*V/W) := by
    calc
      _ ≤ ∏ x ∈ s, Real.exp (2*η*r x/W) := Finset.prod_le_prod (by
        intro x hx
        have nonneg := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht (rBound x hx).1))
        positivity) exponent
      _ = _ := by rw [← Real.exp_sum,← Finset.sum_div,← Finset.mul_sum]
  have point (T : Finset α) :
      (if 3*η*V ≤ ∑ e ∈ T, r e then (1:ℝ) else 0) ≤
        Real.exp (-t*(3*η*V))*Real.exp (t*(∑ e ∈ T, r e)) := by
    split_ifs with hh
    · rw [← Real.exp_add]; apply Real.one_le_exp_iff.mpr
      linarith only [mul_le_mul_of_nonneg_left hh ht]
    · positivity
  have event := div_le_div_of_nonneg_right (Finset.sum_le_sum (s:=s.powersetCard k)
    (fun T _ => point T)) (show 0 ≤ ((s.powersetCard k).card:ℝ) by positivity)
  rw [← Finset.mul_sum,mul_div_assoc] at event
  apply event.trans
  apply (mul_le_mul_of_nonneg_left (mgf.trans prodBound) (Real.exp_nonneg _)).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [t,V]; ring_nf; exact le_refl _

end MatchingPTAS.PrefixSampling
