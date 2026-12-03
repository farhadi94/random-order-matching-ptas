import MatchingPTAS.PrefixInput
import MatchingPTAS.LengthGrid

/-! The selected completed length and the two error events in the
bounded-weight reduction, evaluated on the actual permutation of records. -/
namespace MatchingPTAS.UnknownLength
open Finset PrefixOrders PrefixSampling LengthGrid
open scoped Classical
variable {n : ℕ}

noncomputable def chosen (factor : ℝ) (hf : 1 < factor) (m : ℕ) : ℕ :=
  if hm : 0 < m then lengthAt factor (Classical.choose (completed_prefix factor hf m hm)) else 0

theorem chosen_spec (factor : ℝ) (hf : 1 < factor) (m : ℕ) (hm : 0 < m) :
    ∃ i, chosen factor hf m=lengthAt factor i ∧ lengthAt factor i ≤ m ∧
      m < lengthAt factor (i+1) ∧ (m:ℝ) ≤ factor*chosen factor hf m := by
  obtain ⟨lo,hi,frac⟩ := (completed_prefix factor hf m hm).choose_spec
  exact ⟨_,dif_pos hm,lo,hi,by rwa [chosen,dif_pos hm]⟩

noncomputable def fail (μ : PMF (Finset (Edge n))) (E : Finset (Edge n))
    (w : Edge n → ℚ) (target : ℝ) : ℝ :=
  ∑ M, (μ M).toReal * if Feasible E M ∧ target ≤ (weight w M:ℝ) then 0 else 1

theorem fail_le_one (μ : PMF (Finset (Edge n))) (E : Finset (Edge n))
    (w : Edge n → ℚ) (target : ℝ) : fail μ E w target ≤ 1 := by
  have norm : ∑ M, (μ M).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun M _ => μ.apply_ne_top M)]
    have total := μ.tsum_coe
    rw [tsum_fintype] at total
    rw [total,ENNReal.toReal_one]
  unfold fail
  apply le_trans _ norm.le
  apply sum_le_sum
  intro M _
  split
  · simpa only [mul_zero] using (ENNReal.toReal_nonneg : 0 ≤ (μ M).toReal)
  · simp only [mul_one,le_refl]

theorem fail_mono (μ : PMF (Finset (Edge n))) {E H : Finset (Edge n)} (sub : H ⊆ E)
    (w : Edge n → ℚ) {s t : ℝ} (ht : s ≤ t) : fail μ E w s ≤ fail μ H w t := by
  unfold fail
  apply sum_le_sum
  intro M _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  by_cases h : Feasible H M ∧ t ≤ (weight w M:ℝ)
  · have h' : Feasible E M ∧ s ≤ (weight w M:ℝ) := ⟨⟨h.1.1.trans sub,h.1.2⟩,ht.trans h.2⟩
    simp only [if_pos h,if_pos h',le_refl]
  · rw [if_neg h]; split <;> norm_num

theorem fail_nonneg (μ : PMF (Finset (Edge n))) (E : Finset (Edge n))
    (w : Edge n → ℚ) (s : ℝ) : 0 ≤ fail μ E w s := by
  unfold fail; exact sum_nonneg (fun M _ => mul_nonneg ENNReal.toReal_nonneg (by split <;> norm_num))

private theorem approximation_factors (η ω q : ℝ) (_hη : 0 ≤ η) (hη' : η ≤ 1) (hω : 0 ≤ ω)
    (loss : ω ≤ q+3*η*ω) : (1-5*η)*ω ≤ (1-η)^2*q := by
  have bound : (1-3*η)*ω ≤ q := by linarith
  have h := mul_le_mul_of_nonneg_left bound (sq_nonneg (1-η))
  have slack := mul_nonneg (mul_nonneg (sq_nonneg η) hω) (show 0 ≤ 7-3*η by linarith)
  linarith only [slack,h]

noncomputable def kernel (A : OnePass n) (q : List (Record n)) := (A.read A.start q).bind A.finish

private theorem subset_const (S : Finset (Record n)) (k : ℕ) (hk : k ≤ S.card) (b : ℝ) :
    subsetMean S k (fun _ => b)=b := by
  have h : 0 < (S.powersetCard k).card := by rw [card_powersetCard]; exact Nat.choose_pos hk
  unfold subsetMean
  simp only [sum_const,nsmul_eq_mul]
  field_simp

theorem prefix_selected_bound (G : GraphInput n) (η W δ : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1) (hW : 1 ≤ W) (hδ : 0 ≤ δ)
    (nonempty : 0 < G.edges.card) (hw : ∀ e ∈ G.edges, (G.w e:ℝ) ≤ W)
    (A : ℕ → OnePass n)
    (fixed : ∀ (S : Finset (Record n)) (valid : S ⊆ G.records),
      orderMean S (fun q => fail (kernel (A S.card) q) (edgeSet S) G.w
        ((1-η)^2*(optimumWeight (edgeSet S) G.w:ℝ))) ≤ δ) :
    let factor := 1+η/W
    let N := chosen factor (by
      have hw0 : 0 < W := by linarith
      dsimp only [factor]; linarith [div_pos hη hw0]) G.edges.card
    let ω : ℝ := optimumWeight G.edges G.w
    orderMean G.records (fun q => fail (kernel (A N) (q.take N)) G.edges G.w ((1-5*η)*ω))
      ≤ δ+Real.exp (-(η*ω/W)) := by
  classical
  have Wpos : 0 < W := by linarith
  let factor := 1+η/W
  have hf : 1 < factor := by dsimp [factor]; linarith [div_pos hη Wpos]
  let N := chosen factor hf G.edges.card
  let k := G.records.card-N
  let P := optimumMatching G.edges G.w
  let ω : ℝ := optimumWeight G.edges G.w
  have hP : Feasible G.edges P := (optimumMatching_spec _ _).1
  have eqP : (weight G.w P:ℝ)=ω := rfl
  have total : ∑ x ∈ G.records, recordWeight P x = ω := by
    rw [recordWeight_sum G P _ (Subset.rfl),edgeSet_records,inter_eq_left.mpr hP.1]; rfl
  have hω : 0 ≤ ω := by
    rw [← total]; apply sum_nonneg; intro x _; unfold recordWeight; split <;> [exact_mod_cast x.positive.le; norm_num]
  obtain ⟨i,hchosen,hlo,_,hfrac⟩ := chosen_spec factor hf G.edges.card nonempty
  have hN : N ≤ G.records.card := by rw [records_card,show N=lengthAt factor i from hchosen]; exact hlo
  have frac : (k:ℝ)/G.records.card ≤ η := by
    have hrecords : 0 < (G.records.card:ℝ) := by rw [records_card]; exact_mod_cast nonempty
    rw [div_le_iff₀ hrecords]
    dsimp [k]; rw [Nat.cast_sub hN,records_card]
    change (G.edges.card:ℝ) ≤ (1+η/W)*(N:ℝ) at hfrac
    have hwη : η/W ≤ η := by apply (div_le_iff₀ Wpos).mpr; simpa using mul_le_mul_of_nonneg_left hW hη.le
    have hN' : (N:ℝ) ≤ G.edges.card := by rw [records_card] at hN; exact_mod_cast hN
    linarith only [hfrac,mul_le_mul_of_nonneg_right hwη (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_left hN' hη.le]
  let bad (T : Finset (Record n)) : ℝ := if 3*η*ω ≤ ∑ x ∈ T, recordWeight P x then 1 else 0
  have htail : subsetMean G.records k bad ≤ Real.exp (-(η*ω/W)) := by
    have bound (x) (hx : x ∈ G.records) : 0 ≤ recordWeight P x ∧ recordWeight P x ≤ W := by
      obtain ⟨he,hwe⟩ := (G.mem_records x).mp hx
      unfold recordWeight; split
      · exact ⟨by exact_mod_cast x.positive.le,by rw [hwe]; exact hw _ he⟩
      · exact ⟨le_refl _,Wpos.le⟩
    have h := large_loss_bound G.records k (by rwa [records_card]) (Nat.sub_le _ _) _ W η Wpos hη.le bound frac
    simpa only [total,bad] using h
  let target := (1-5*η)*ω
  let F (_T : Finset (Record n)) (p : List (Record n)) := fail (kernel (A N) p) G.edges G.w target
  have conditional (T) (hT : T ∈ G.records.powersetCard k) :
      orderMean (G.records \ T) (F T) ≤ bad T+δ := by
    have hsub := (mem_powersetCard.mp hT).1
    let S := G.records \ T
    have hS : S ⊆ G.records := sdiff_subset
    have cardS : S.card=N := by
      dsimp [S]; rw [card_sdiff_of_subset hsub,(mem_powersetCard.mp hT).2]; dsimp [k]; omega
    have pred := prefix_benchmark G P hP T hsub
    rw [eqP] at pred
    by_cases high : 3*η*ω ≤ ∑ x ∈ T, recordWeight P x
    · rw [show bad T=1 from if_pos high]
      have hle := sum_le_sum (s:=orders S) (fun p _ => fail_le_one (kernel (A N) p) G.edges G.w target)
      have hlen : 0 < (S.card.factorial:ℝ) := by positivity
      change (∑ p ∈ orders S, fail _ _ _ _)/(S.card.factorial:ℝ) ≤ 1+δ
      rw [div_le_iff₀ hlen]
      simp only [sum_const,nsmul_eq_mul,mul_one,card_orders] at hle
      linarith only [hle,mul_nonneg hδ hlen.le]
    · rw [show bad T=0 from if_neg high,zero_add]
      have low : ω ≤ (optimumWeight (edgeSet S) G.w:ℝ)+3*η*ω := by
        change ω ≤ (optimumWeight (edgeSet S) G.w:ℝ)+_ at pred; linarith
      have htarget := approximation_factors η ω _ hη.le hη' hω low
      have subE : edgeSet S ⊆ G.edges := by rw [←edgeSet_records G]; exact image_subset_image hS
      have good := fixed S hS
      rw [cardS] at good
      apply le_trans _ good
      exact div_le_div_of_nonneg_right (sum_le_sum (fun p _ => fail_mono (kernel (A N) p) subE G.w htarget))
        (by positivity)
  change orderMean G.records (fun q => F (q.drop N).toFinset (q.take N)) ≤ _
  rw [split_mean G.records N hN F]
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum conditional) (by positivity)) _
  change subsetMean G.records k (fun T => bad T+δ) ≤ _
  unfold subsetMean
  rw [sum_add_distrib,add_div]
  have hc := subset_const G.records k (Nat.sub_le _ _) δ
  unfold subsetMean at htail hc
  linarith only [htail,hc]

end MatchingPTAS.UnknownLength
