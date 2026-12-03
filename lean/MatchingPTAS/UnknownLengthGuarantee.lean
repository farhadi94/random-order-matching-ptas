import MatchingPTAS.UnknownLengthMachine

/-! The bounded-weight unknown-length wrapper in the repository's one-pass
success-probability model. -/
namespace MatchingPTAS.UnknownLength
open Finset PrefixOrders
open scoped Classical
variable {n : ℕ}

private theorem output_atom (A : OnePass n) (G : GraphInput n) (M : Finset (Edge n)) :
    ((A.output G) M).toReal=∑ q ∈ G.orders, (G.uniformOrder q).toReal*((kernel A q) M).toReal := by
  unfold OnePass.output
  rw [PMF.bind_apply,tsum_eq_sum (s:=G.orders) (fun q hq => show
    G.uniformOrder q * (((A.read A.start q).bind A.finish) M)=0 by
      rw [(G.uniformOrder.apply_eq_zero_iff q).mpr (fun hs => hq
        ((G.mem_orders q).mpr ((G.uniformOrder_support q).mp hs))),zero_mul])]
  rw [ENNReal.toReal_sum (fun q _ => ENNReal.mul_ne_top (G.uniformOrder.apply_ne_top q)
    (((A.read A.start q).bind A.finish).apply_ne_top M))]
  simp only [ENNReal.toReal_mul,kernel]

private theorem output_fail (A : OnePass n) (G : GraphInput n) (target : ℝ) :
    fail (A.output G) G.edges G.w target =
      ∑ q ∈ G.orders, (G.uniformOrder q).toReal*fail (kernel A q) G.edges G.w target := by
  unfold fail
  simp_rw [output_atom,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro q hq
  apply sum_congr rfl; intro M _
  ring

theorem success_add_failure (A : OnePass n) (G : GraphInput n) (η : ℝ) :
    (A.successProbability G η).toReal +
      fail (A.output G) G.edges G.w ((1-η)*(optimumWeight G.edges G.w:ℝ))=1 := by
  let μ := A.output G
  unfold OnePass.successProbability
  rw [PMF.toOuterMeasure_apply,tsum_fintype]
  change (∑ M, {M | G.good η M}.indicator (⇑μ) M).toReal + fail μ _ _ _=1
  rw [ENNReal.toReal_sum (fun M _ => by
    by_cases h : G.good η M
    · simpa [Set.indicator_of_mem (s:={N | G.good η N}) (a:=M) h] using μ.apply_ne_top M
    · simp [Set.indicator_of_notMem (s:={N | G.good η N}) (a:=M) h])]
  unfold fail
  rw [←sum_add_distrib]
  have each (M : Finset (Edge n)) : ({M | G.good η M}.indicator (⇑μ) M).toReal +
      (μ M).toReal*(if Feasible G.edges M ∧ (1-η)*(optimumWeight G.edges G.w:ℝ) ≤ (weight G.w M:ℝ)
      then 0 else 1)=(μ M).toReal := by
    by_cases h : G.good η M
    · rw [Set.indicator_of_mem (s:={N | G.good η N}) (a:=M) h]
      unfold GraphInput.good at h
      rw [if_pos h]; ring
    · rw [Set.indicator_of_notMem (s:={N | G.good η N}) (a:=M) h]
      unfold GraphInput.good at h
      rw [if_neg h]; simp
  simp only [each]
  rw [←ENNReal.toReal_sum (fun M _ => μ.apply_ne_top M)]
  have norm := μ.tsum_coe
  rw [tsum_fintype] at norm
  simp only [norm,ENNReal.toReal_one]

/-- Transfer to the precise one-pass success probability. The fixed-length
assumption already includes matching recovery (the two 1−η factors). -/
theorem one_pass_success (G : GraphInput n) (η W δ₀ δ₁ : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1) (hW : 1 ≤ W) (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 < δ₁)
    (unit : ∀ e ∈ G.edges, 1 ≤ G.w e) (cap : ∀ e ∈ G.edges, (G.w e:ℝ) ≤ W)
    (A : ℕ → OnePass n)
    (fixed : ∀ (G' : GraphInput n), G'.records ⊆ G.records → G'.w=G.w →
      1-δ₀ ≤ ((A G'.edges.card).successProbability G' (1-(1-η)^2)).toReal) :
    let factor := 1+η/W
    let hf : 1 < factor := by
      have h : 0 < W := by linarith
      dsimp only [factor]; linarith [div_pos hη h]
    1-δ₀-δ₁ ≤ ((machine n factor hf (quota n η W δ₁) A).successProbability G (5*η)).toReal := by
  let factor := 1+η/W
  have hf : 1 < factor := by
    have h : 0 < W := by linarith
    dsimp only [factor]; linarith [div_pos hη h]
  let B := quota n η W δ₁
  let algo := machine n factor hf B A
  have h := bounded_weight_unknown_length G η W δ₀ δ₁ hη hη' hW hδ₀ hδ₁ unit cap A (by
    intro G' hsub hw
    have hg := fixed G' hsub hw
    have hh := success_add_failure (A G'.edges.card) G' (1-(1-η)^2)
    rw [output_fail,sub_sub_cancel] at hh
    linarith only [hg,hh])
  have hh := success_add_failure algo G (5*η)
  rw [output_fail] at hh
  have eq (q) (hq : q ∈ G.orders) : kernel algo q=eofKernel factor hf B A q :=
    machine_law G factor hf B A q hq
  have sumEq := sum_congr (s₁:=G.orders) rfl (fun q hq => congrArg
    (fun μ => (G.uniformOrder q).toReal*fail μ G.edges G.w ((1-5*η)*(optimumWeight G.edges G.w:ℝ))) (eq q hq))
  rw [sumEq] at hh
  change 1-δ₀-δ₁ ≤ (algo.successProbability G (5*η)).toReal
  linarith only [hh,h]

end MatchingPTAS.UnknownLength
