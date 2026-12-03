import MatchingPTAS.PrefixSampling
import MatchingPTAS.ArrivalOrder
import MatchingPTAS.ClockHistory
import MatchingPTAS.SamplingPatternTail

/-! Weighted early-prefix confidence on the finite grid of arrival clocks.
Conditioning on a relabeling preserves the full product law; the sorted
positions are exactly the chronologically early physical labels. -/
namespace MatchingPTAS.ClockPrefix
open Finset Concentration ArrivalOrder
variable {m K : ℕ}

noncomputable abbrev clockLaw (K : ℕ) := PMF.uniformOfFintype (Fin (K+1))
noncomputable def marked (S : Finset (Fin (K+1))) (r : Fin m → ℝ) (z : Fin m → Fin (K+1)) : ℝ :=
  ∑ i, if z i ∈ S then r i else 0

private theorem one_factor (S : Finset (Fin (K+1))) (a : ℝ) :
    oneMean (clockLaw K) (fun u => if u ∈ S then Real.exp a else 1) =
    1+((S.card:ℝ)/(K+1))*(Real.exp a-1) := by
  classical
  have atom (u : Fin (K+1)) : ((clockLaw K) u).toReal=((K:ℝ)+1)⁻¹ := by
    simp [clockLaw,PMF.uniformOfFintype_apply,ENNReal.toReal_add]
  unfold oneMean
  simp_rw [atom]
  rw [←mul_sum]
  have expr (u : Fin (K+1)) : (if u ∈ S then Real.exp a else (1:ℝ)) =
      1+(if u ∈ S then Real.exp a-1 else 0) := by by_cases h : u ∈ S <;> simp [h]
  simp only [expr,sum_add_distrib,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,
    card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  field_simp

theorem early_clock_tail (S : Finset (Fin (K+1))) (r : Fin m → ℝ) (W η : ℝ)
    (hW : 0 < W) (bound : ∀ i, 0 ≤ r i ∧ r i ≤ W)
    (pLe : (S.card:ℝ)/(K+1) ≤ η) :
    productMean (fun _ => clockLaw K) (fun z => if 3*η*(∑ i, r i) ≤ marked S r z then (1:ℝ) else 0)
      ≤ Real.exp (-(η*(∑ i, r i)/W)) := by
  classical
  let p := (S.card:ℝ)/(K+1)
  let V := ∑ i, r i
  let a := 1/W
  let g (i : Fin m) (u : Fin (K+1)) := if u ∈ S then Real.exp (a*r i) else 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hη : 0 ≤ η := hp.trans pLe
  have exp_eq (z : Fin m → Fin (K+1)) : Real.exp (a*marked S r z)=∏ i, g i (z i) := by
    unfold marked; rw [mul_sum,Real.exp_sum]; apply prod_congr rfl; intro i _
    by_cases h : z i ∈ S <;> simp [g,h]
  have b (i : Fin m) : oneMean (clockLaw K) (g i) ≤ Real.exp (2*η*r i/W) := by
    rw [show oneMean (clockLaw K) (g i)=_ from one_factor S (a*r i)]
    have chord := PrefixSampling.exp_mass_chord (t:=a) hW ha.le (bound i).1 (bound i).2
    have hw' : a*W=1 := by dsimp [a]; field_simp
    rw [hw'] at chord
    have R := mul_le_mul_of_nonneg_left (show Real.exp 1-1 ≤ 2 by linarith [Real.exp_one_lt_three])
      (div_nonneg (bound i).1 hW.le)
    have h := mul_le_mul_of_nonneg_left (chord.trans R) hp
    have h' := mul_le_mul_of_nonneg_right pLe (show 0 ≤ r i/W*2 by
      exact mul_nonneg (div_nonneg (bound i).1 hW.le) (by norm_num))
    change p*_ ≤ _ at h'
    have eq : η*(r i/W*2) = 2*η*r i/W := by ring
    rw [eq] at h'
    apply le_trans _ (Real.add_one_le_exp _)
    change 1+p*(Real.exp (a*r i)-1) ≤ _
    linarith only [h,h']
  have mgf : productMean (fun _ => clockLaw K) (fun z => Real.exp (a*marked S r z))
      ≤ Real.exp (2*η*V/W) := by
    simp_rw [exp_eq]; rw [product_test]
    calc
      _ ≤ ∏ i, Real.exp (2*η*r i/W) := prod_le_prod (by
        intro i _; unfold oneMean; apply sum_nonneg; intro u _
        apply mul_nonneg ENNReal.toReal_nonneg
        dsimp [g]; split <;> positivity) (fun i _ => b i)
      _ = _ := by rw [←Real.exp_sum,←sum_div,←mul_sum]
  have hpoint (z : Fin m → Fin (K+1)) :
      (if 3*η*V ≤ marked S r z then (1:ℝ) else 0) ≤ Real.exp (-a*(3*η*V))*Real.exp (a*marked S r z) := by
    split_ifs with h
    · rw [← Real.exp_add]; apply Real.one_le_exp_iff.mpr; linarith only [mul_le_mul_of_nonneg_left h ha.le]
    · positivity
  have expect := product_mono (fun _ => clockLaw K) hpoint
  rw [product_scale] at expect
  apply expect.trans
  apply (mul_le_mul_of_nonneg_left mgf (Real.exp_nonneg _)).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [a,V]; ring_nf; exact le_refl _

/-- Independently uniformly permuting the labels before sorting clocks leaves
the preceding tail bound unchanged, for each fixed choice of the permutation. -/
theorem early_labels_tail (π : Equiv.Perm (Fin m)) (S : Finset (Fin (K+1))) (r : Fin m → ℝ) (W η : ℝ)
    (hW : 0 < W) (bound : ∀ i, 0 ≤ r i ∧ r i ≤ W) (pLe : (S.card:ℝ)/(K+1) ≤ η) :
    productMean (fun _ => clockLaw K) (fun z =>
      if 3*η*(∑ i, r i) ≤ marked S r (labelClocks z π) then (1:ℝ) else 0)
      ≤ Real.exp (-(η*(∑ i, r i)/W)) := by
  have mass (z) : marked S r (labelClocks z π)=marked S (fun i => r (π i)) z := by
    unfold marked labelClocks
    have h := Equiv.sum_comp π (fun i => if z (π.symm i) ∈ S then r i else 0)
    simpa using h.symm
  have h := early_clock_tail S (fun i => r (π i)) W η hW (fun i => bound _) pLe
  simpa only [mass,Equiv.sum_comp π r] using h

end MatchingPTAS.ClockPrefix
