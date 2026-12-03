import MatchingPTAS.ImprovementSeedRound
import MatchingPTAS.SamplingConcentration

/-! # One-round progress with fresh independent fair vertex bits -/
noncomputable section
namespace MatchingPTAS.Improvement
open Concentration
variable {n : ℕ}

def fairBit : PMF Bool := PMF.ofFintype (fun _ => ENNReal.ofReal (1/2)) (by
  rw [Fintype.sum_bool]; norm_num [← ENNReal.ofReal_add])

theorem fairBit_mass (b : Bool) : (fairBit b).toReal = 1/2 := by
  change (ENNReal.ofReal (1/2)).toReal = _; norm_num

def indicator (s : Finset (Fin n)) (target : Fin n → Bool) (z : Fin n → Bool) : ℝ :=
  if ∀ v ∈ s, z v = target v then 1 else 0

theorem fair_exact (s : Finset (Fin n)) (target : Fin n → Bool) :
    productMean (fun _ : Fin n => fairBit) (indicator s target) = (1/2 : ℝ)^s.card := by
  classical
  let factor (i : Fin n) (b : Bool) : ℝ := if i ∈ s ∧ b ≠ target i then 0 else 1
  have factors (z : Fin n → Bool) : indicator s target z = ∏ i, factor i (z i) := by
    by_cases h : ∀ i ∈ s, z i = target i
    · have h' (i) : factor i (z i) = 1 := if_neg (fun ⟨hi,hn⟩ => hn (h i hi))
      rw [show indicator s target z = 1 from if_pos h]; simp [h']
    · have fail := h
      push Not at fail
      obtain ⟨i,hi,hn⟩ := fail
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (show factor i (z i) = 0 from by simp [factor,hi,hn])]
      exact if_neg h
  conv_lhs => enter [2,z]; rw [factors]
  rw [product_test]
  have marg (i : Fin n) : oneMean fairBit (factor i) = if i ∈ s then 1/2 else 1 := by
    unfold oneMean; rw [Fintype.sum_bool]
    by_cases hi : i ∈ s <;> cases h : target i <;> norm_num [factor,hi,h,fairBit_mass]
  simp_rw [marg]
  rw [← Finset.prod_filter]; simp

variable {I : Type*} [DecidableEq I]

def passCount (chosen : Finset I) (reads : I → Finset (Fin n)) (target : I → Fin n → Bool)
    (z : Fin n → Bool) : ℝ := ∑ i ∈ chosen, indicator (reads i) (target i) z

theorem count_mean (chosen : Finset I) (reads : I → Finset (Fin n)) (target : I → Fin n → Bool) :
    productMean (fun _ : Fin n => fairBit) (passCount chosen reads target) =
      ∑ i ∈ chosen, (1/2 : ℝ)^(reads i).card := by
  classical
  change productMean _ (fun z => ∑ i ∈ chosen, indicator (reads i) (target i) z) = _
  induction chosen using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; simpa using product_scale (fun _ : Fin n => fairBit) 0 (fun _ => 1)
  | @insert i s hn ih =>
    simp only [Finset.sum_insert hn] at ih ⊢
    rw [product_add, fair_exact, ih]

omit [DecidableEq I] in
theorem count_difference (chosen : Finset I) (reads : I → Finset (Fin n)) (target : I → Fin n → Bool)
    (sep : Separated chosen reads) : BoundedDifferences
      (fun v => if v ∈ chosen.biUnion reads then 1 else 0) (passCount chosen reads target) := by
  classical
  intro v x y agree
  have point (i) : indicator (reads i) (target i) x ≤ indicator (reads i) (target i) y +
      (if v ∈ reads i then 1 else 0) := by
    by_cases hv : v ∈ reads i
    · simp only [hv,if_true, indicator]; split_ifs <;> norm_num
    · have eq : (∀ j ∈ reads i, x j = target i j) ↔ (∀ j ∈ reads i, y j = target i j) := by
        apply forall₂_congr; intro j hj
        rw [agree j (fun h => hv (h ▸ hj))]
      simp [indicator,hv,eq]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ chosen) => point i)
  simp only [Finset.sum_add_distrib] at hs
  apply hs.trans
  apply add_le_add_right
  by_cases hv : v ∈ chosen.biUnion reads
  · obtain ⟨k,hk,hkr⟩ := Finset.mem_biUnion.mp hv
    simp only [hv, if_true]
    rw [Finset.sum_eq_single k]
    · simp [hkr]
    · intro j hj hne
      have hnot : v ∉ reads j := fun h => Finset.disjoint_left.mp (sep j hj k hk hne) h hkr
      simp [hnot]
    · intro hn; exact (hn hk).elim
  · have hn (i) (hi : i ∈ chosen) : v ∉ reads i := fun hr => hv (Finset.mem_biUnion.mpr ⟨i,hi,hr⟩)
    simp [hv, Finset.sum_eq_zero (fun i hi => if_neg (hn i hi) : ∀ i ∈ chosen, (if v ∈ reads i then (1:ℝ) else 0) = 0)]

/-- At least half the guaranteed mean is realized except with probability
exponentially small in the number of tests, for bounded nonempty read sets. -/
theorem isolation_lower (chosen : Finset I) (reads : I → Finset (Fin n)) (target : I → Fin n → Bool)
    (sep : Separated chosen reads) (D : ℕ) (width : ∀ i ∈ chosen, (reads i).card ≤ D)
    (nonempty : (chosen.biUnion reads).Nonempty) :
    let m := (chosen.card : ℝ)
    let p := (1/2 : ℝ)^D
    productMean (fun _ : Fin n => fairBit) (fun z => if passCount chosen reads target z ≤ p*m/2 then 1 else 0)
      ≤ Real.exp (-(p^2*m)/(2*D)) := by
  classical
  let U := chosen.biUnion reads
  let c (v : Fin n) : ℝ := if v ∈ U then 1 else 0
  let p := (1/2 : ℝ)^D
  let m := (chosen.card : ℝ)
  let f := passCount chosen reads target
  let μ := fun _ : Fin n => fairBit
  have hsum : ∑ v, (c v)^2 = (U.card : ℝ) := by
    simp only [c,ite_pow,one_pow,zero_pow (by decide : 2≠0)]; simp
  have hU : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty)
  have hbound : (U.card:ℝ) ≤ m * D := by
    have hn : U.card ≤ chosen.card * D := calc
      _ ≤ ∑ i ∈ chosen, (reads i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ chosen, D := Finset.sum_le_sum width
      _ = _ := by simp
    dsimp [m]; exact_mod_cast hn
  have hm : 0 < m := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg D)]
  have hD : (0:ℝ) < D := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hm.le h]
  have hp : 0 < p := by dsimp [p]; positivity
  have avg : p*m ≤ productMean μ f := by
    rw [show productMean μ f = _ from count_mean chosen reads target]
    calc
      _ = ∑ _i ∈ chosen, p := by simp [m,mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one (by norm_num) (by norm_num) (width i hi)
  have tail := bounded_differences_lower μ f c (fun i => by dsimp [c]; split <;> norm_num)
    (count_difference chosen reads target sep) (p*m/2) (by positivity) (hsum ▸ hU)
  rw [hsum] at tail
  apply (product_mono μ (fun x => show (if f x ≤ p*m/2 then (1:ℝ) else 0) ≤
      (if f x ≤ productMean μ f - p*m/2 then 1 else 0) by split_ifs <;> linarith)).trans (tail.trans ?_)
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff₀ hU (by positivity : 0 < 2*(D:ℝ))).mpr
  nlinarith [mul_le_mul_of_nonneg_left hbound (show 0 ≤ p^2*m by positivity)]
end MatchingPTAS.Improvement
