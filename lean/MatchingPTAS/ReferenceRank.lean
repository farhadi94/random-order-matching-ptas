import MatchingPTAS.ReferenceConfidence
import MatchingPTAS.PatternWeightCap

/-! Matching-number-scale bounds for the eligibility approximation. Choosing
the sample threshold from the desired confidence keeps all constants independent
of n, the stream, and the runtime choice of the local rule. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open LocalPatterns Concentration Finset
open scoped NNReal

theorem score_l1_on_rank (R d : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p≤1) {A γ : ℝ}
    (hA : 0<A) (hγ : 0<γ) :
    ∃ (P : Polynomial ℚ) (b : ℝ) (s : ℕ), 0<b ∧ ∀ {m n ℓ : ℕ} (e : Fin m → Edge n)
      (r : ℝ), 0<m → 0<ℓ → (m:ℝ)≤A*r → b*(1+ℓ)^s≤r →
      ∀ (rule : (Fin m → Bool) → Fin n → Finset (Edge n) → ℚ)
        (_ : ∀ z v Q, rule z v Q=0 ∨ rule z v Q=1),
        productMean (fun _ : Fin m => sampleCoin p hp') (fun z =>
          if γ*r ≤ ∑ v, |score P R d (remaining e z) v (rule z v) - answer R d (remaining e z) v (rule z v)|
          then 1 else 0) ≤ (1+n)*Real.exp (-(ℓ:ℝ)) := by
  let η := γ/(2*A)
  obtain ⟨P,c,s,hc,tail⟩ := surrogate_l1_tail R d p hp hp' (η:=η) (by dsimp [η]; positivity)
  have ppos : 0<(p:ℝ) := by exact_mod_cast hp
  obtain ⟨h,b,hb,conf⟩ := reference_confidence (p:=(p:ℝ)) (A:=A) (γ:=γ/2) (c:=c)
    ppos (by exact_mod_cast hp') hA (by positivity) hc s
  refine ⟨P,b,2*s+1,hb,fun {m n ℓ} e r hm hl med gate rule binary => ?_⟩
  let D := h*ℓ
  let t := γ/2*r
  have rpos : 0<r := lt_of_lt_of_le (by positivity : 0<b*(1+(ℓ:ℝ))^(2*s+1)) gate
  have bud := conf hl hm med gate
  have localTail := tail e hm rule binary D t (by dsimp [t]; positivity)
  have small : η*m+t ≤ γ*r := by
    have step := mul_le_mul_of_nonneg_left med (show 0≤η by dsimp [η]; positivity)
    have eq : η*(A*r) = γ/2*r := by dsimp [η]; field_simp
    rw [eq] at step
    dsimp [t]; linarith
  refine le_trans ?_ (localTail.trans ?_)
  · apply product_mono; intro z; split_ifs <;> try norm_num
    linarith
  · have u := add_le_add bud.2 (mul_le_mul_of_nonneg_left bud.1 (Nat.cast_nonneg (α:=ℝ) n))
    calc
      _ ≤ Real.exp (-(ℓ:ℝ))+n*Real.exp (-(ℓ:ℝ)) := u
      _ = _ := by ring

theorem score_l2_on_rank (P : Polynomial ℚ) (R d : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p≤1)
    {A : ℝ} (hA : 0<A) :
    ∃ (C b : ℝ) (s : ℕ), 0<C ∧ 0<b ∧ ∀ {m n ℓ : ℕ} (e : Fin m → Edge n)
      (r : ℝ), 0<m → 0<ℓ → (m:ℝ)≤A*r → b*(1+ℓ)^s≤r →
      ∀ (rule : (Fin m → Bool) → Fin n → Finset (Edge n) → ℚ)
        (_ : ∀ z v Q, rule z v Q=0 ∨ rule z v Q=1),
        productMean (fun _ : Fin m => sampleCoin p hp') (fun z =>
          let H := remaining e z
          if C*r ≤ ∑ v, (score P R d H v (rule z v) -
            Eligibility.indicator (eligibleCore P R d H (rule z)) v)^2 then 1 else 0) ≤
          (1+n)*Real.exp (-(ℓ:ℝ)) := by
  obtain ⟨C,c,s,hC,hc,tail⟩ := surrogate_l2_tail P R d p hp hp'
  have ppos : 0<(p:ℝ) := by exact_mod_cast hp
  obtain ⟨h,b,hb,conf⟩ := reference_confidence (p:=(p:ℝ)) (A:=A) (γ:=1) (c:=c)
    ppos (by exact_mod_cast hp') hA zero_lt_one hc s
  refine ⟨2*C*A+1,b,2*s+1,by positivity,hb,fun {m n ℓ} e r hm hl med gate rule binary => ?_⟩
  have rpos : 0<r := lt_of_lt_of_le (by positivity : 0<b*(1+(ℓ:ℝ))^(2*s+1)) gate
  have bud := conf hl hm med gate
  have localTail := tail e hm rule binary (h*ℓ) r rpos.le
  have small : 2*(m:ℝ)*C+r ≤ (2*C*A+1)*r := by nlinarith only [mul_le_mul_of_nonneg_left med hC]
  refine le_trans ?_ (localTail.trans ?_)
  · apply product_mono; intro z; dsimp only; split_ifs <;> try norm_num
    linarith
  · have u := add_le_add bud.2 (mul_le_mul_of_nonneg_left bud.1 (Nat.cast_nonneg (α:=ℝ) n))
    simp only [one_mul] at u
    calc
      _ ≤ Real.exp (-(ℓ:ℝ))+n*Real.exp (-(ℓ:ℝ)) := u
      _ = _ := by ring

end MatchingPTAS.EndpointSample
