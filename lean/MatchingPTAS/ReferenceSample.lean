import MatchingPTAS.ReferenceRank
import MatchingPTAS.CensorMoments

/-! A single initial sample controls all later degree truncations and the
vertex weights used in all stage concentration bounds. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open Finset LocalPatterns Concentration
open scoped NNReal

theorem moment_on_rank (k : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p≤1) {A : ℝ} (hA : 0<A) :
    ∃ (h : ℕ) (C b : ℝ) (s : ℕ), 0<C ∧ 0<b ∧ ∀ {n m ℓ : ℕ} (e : Fin m → Edge n)
      {r : ℝ}, 0<m → 0<ℓ → (m:ℝ)≤A*r → b*(1+ℓ)^s≤r →
      let H := fun z => remaining e z
      productMean (fun _ : Fin m => sampleCoin p hp') (fun z =>
        if (∃ v, h*ℓ < (incident (H z) v).card) ∨
          C*r ≤ ∑ v ∈ active e z, ((1+2*(incidentLabels e v).card : ℕ):ℝ)^k
        then 1 else 0) ≤ (1+2*n)*Real.exp (-(ℓ:ℝ)) := by
  classical
  have ppos : 0<(p:ℝ) := by exact_mod_cast hp
  obtain ⟨h,b,hb,conf⟩ := reference_confidence (p:=(p:ℝ)) (A:=A) (γ:=1) (c:=(2:ℝ)^k)
    ppos (by exact_mod_cast hp') hA zero_lt_one (by positivity) k
  let C := (2/(p:ℝ))^k*k.factorial*Real.exp p
  have cpos : 0<C := by dsimp [C]; positivity
  refine ⟨h,2*A*C+1,b,2*k+1,by positivity,hb,?_⟩
  intro n m ℓ e r hm hl mc gate H
  let D := h*ℓ
  let μ := fun _ : Fin m => sampleCoin p hp'
  let hub := fun (z : Fin m → Bool) => ∃ v,D<(incident (H z) v).card
  let moment := fun z => ∑ v ∈ active e z, ((1+2*(incidentLabels e v).card:ℕ):ℝ)^k
  let prob := Real.exp (-(ℓ:ℝ))
  have rp : 0<r := lt_of_lt_of_le (by positivity : 0<b*(1+(ℓ:ℝ))^(2*k+1)) gate
  have lk := conf hl hm mc gate
  have old := surviving_moment_tail e p hp hp' k D r hm rp.le
  have denom : (m:ℝ)*(2*((1+2*(D:ℝ))^k))^2 ≤ (m:ℝ)*(2*((2:ℝ)^k*(1+D)^k))^2 := by
    rw [← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have em : Real.exp (-2*r^2/(m*(2*((1+2*(D:ℝ))^k))^2)) ≤ prob := by
    apply le_trans _ (by simpa only [one_mul] using lk.2)
    apply Real.exp_le_exp.mpr
    simp only [neg_mul,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) denom
  have cent : 2*m*C+r ≤ (2*A*C+1)*r := by nlinarith only [mul_le_mul_of_nonneg_right mc cpos.le]
  have hbad : productMean μ (fun z => if hub z then 1 else 0) ≤ n*prob :=
    (remaining_max_degree_tail e p hp' D).trans (mul_le_mul_of_nonneg_left lk.1 (Nat.cast_nonneg _))
  have mbad : productMean μ (fun z => if 2*m*C+r ≤ moment z then 1 else 0) ≤ prob+n*prob :=
    old.trans (add_le_add em (mul_le_mul_of_nonneg_left lk.1 (Nat.cast_nonneg _)))
  change productMean μ (fun z => if hub z ∨ (2*A*C+1)*r ≤ moment z then 1 else 0) ≤ _
  have union := product_mono μ (g:=fun z => (if hub z then (1:ℝ) else 0) +
    (if 2*m*C+r ≤ moment z then 1 else 0)) (f:=fun z =>
    if hub z ∨ (2*A*C+1)*r ≤ moment z then 1 else 0) (by intro z; split_ifs <;> grind)
  rw [product_add] at union
  exact union.trans ((add_le_add hbad mbad).trans_eq (by dsimp [prob]; ring))

/-- A single draw supplies both score guarantees required by the sampling
rule, even when the local labels are chosen from that same draw. -/
theorem approximation_on_rank (R d : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p≤1)
    {A γ : ℝ} (hA : 0<A) (hγ : 0<γ) :
    ∃ (P : Polynomial ℚ) (C b : ℝ) (s : ℕ), 0<C ∧ 0<b ∧ ∀ {m n ℓ : ℕ} (e : Fin m → Edge n)
      (r : ℝ), 0<m → 0<ℓ → (m:ℝ)≤A*r → b*(1+ℓ)^s≤r →
      ∀ (rule : (Fin m → Bool) → Fin n → Finset (Edge n) → ℚ)
        (_ : ∀ z v Q, rule z v Q=0 ∨ rule z v Q=1),
        let H := fun z => remaining e z
        let val := fun z v => score P R d (H z) v (rule z v)
        let chi := fun z => Eligibility.indicator (eligibleCore P R d (H z) (rule z))
        productMean (fun _ : Fin m => sampleCoin p hp') (fun z =>
          if (γ*r ≤ ∑ v, |val z v - answer R d (H z) v (rule z v)|) ∨ (C*r ≤ ∑ v,(val z v - chi z v)^2)
          then 1 else 0) ≤ 2*(1+n)*Real.exp (-(ℓ:ℝ)) := by
  classical
  obtain ⟨P,b₁,s₁,hb₁,one⟩ := score_l1_on_rank R d p hp hp' hA hγ
  obtain ⟨C,b₂,s₂,hC,hb₂,two⟩ := score_l2_on_rank P R d p hp hp' hA
  refine ⟨P,C,b₁+b₂,max s₁ s₂,hC,by positivity,?_⟩
  intro m n ℓ e r hm hl mc gate rule binary H val chi
  let F₁ := fun z => γ*r ≤ ∑ v, |val z v-answer R d (H z) v (rule z v)|
  let F₂ := fun z => C*r ≤ ∑ v,(val z v-chi z v)^2
  have base : 1≤1+(ℓ:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have g₁ : b₁*(1+(ℓ:ℝ))^s₁≤r := (mul_le_mul (show b₁≤b₁+b₂ by linarith)
    (pow_le_pow_right₀ base (le_max_left _ _)) (by positivity) (by positivity)).trans gate
  have g₂ : b₂*(1+(ℓ:ℝ))^s₂≤r := (mul_le_mul (show b₂≤b₁+b₂ by linarith)
    (pow_le_pow_right₀ base (le_max_right _ _)) (by positivity) (by positivity)).trans gate
  let μ := fun _ : Fin m => sampleCoin p hp'
  have oneB : productMean μ (fun z => if F₁ z then 1 else 0) ≤ _ := one e r hm hl mc g₁ rule binary
  have twoB : productMean μ (fun z => if F₂ z then 1 else 0) ≤ _ := two e r hm hl mc g₂ rule binary
  have union := product_mono μ (f:=fun z => if F₁ z ∨ F₂ z then (1:ℝ) else 0)
    (g:=fun z => (if F₁ z then 1 else 0)+(if F₂ z then 1 else 0)) (by intro z; split_ifs <;> grind)
  rw [product_add] at union
  exact union.trans ((add_le_add oneB twoB).trans_eq (by ring))

end MatchingPTAS.EndpointSample
