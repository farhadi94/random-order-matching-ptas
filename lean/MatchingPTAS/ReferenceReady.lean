import MatchingPTAS.ReferenceWeight
import MatchingPTAS.PatternCore
import MatchingPTAS.SamplingPatternTail

/-! A single event for the initial physical sample. The polynomial for the
score and the bound on the maximum vertex weight are fixed before the moment
order required by the training schedule. This includes an empty initial
reference graph, as occurs in the first outer round. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open Finset LocalPatterns Concentration
open scoped NNReal Classical

structure ReferenceReady (P : Polynomial ℚ) (R d k ℓ : ℕ) (r γ E c : ℝ) (h : ℕ) (C : ℝ)
    (edge : Fin m → Edge n) (z : Fin m → Bool) (rule : Fin n → Finset (Edge n) → ℚ) : Prop where
  accurate : ∑ v, |score P R d (remaining edge z) v (rule v)-answer R d (remaining edge z) v (rule v)|≤γ*r
  square : ∑ v,(stageWeight P R d (remaining edge z) rule v-1)^2≤E*r
  maxWeight : ∀ v,stageWeight P R d (remaining edge z) rule v≤c*(1+ℓ)^h
  moment : (∑ v∈active edge z,((1+2*(incidentLabels edge v).card:ℕ):ℝ)^k)≤C*r

theorem empty_reference (P : Polynomial ℚ) (R d k ℓ h : ℕ) (r γ E c C : ℝ)
    (hr : 0≤r) (hγ : 0≤γ) (hE : 0≤E) (hc : 1≤c) (hC : 0≤C)
    (edge : Fin 0 → Edge n) (z : Fin 0 → Bool) (rule : Fin n → Finset (Edge n) → ℚ) (iso : ∀ v,rule v ∅=1) :
    ReferenceReady P R d k ℓ r γ E c h C edge z rule := by
  classical
  have no : remaining edge z=∅ := by simp [remaining]
  have empty : active edge z=∅ := by simp [active,coveredVertices]
  have sc (v) := isolate_score (H:=∅) v R ((1+2*d)^R*d) d P (rule v) (by simp)
  have val (v) : score P R d ∅ v (rule v)=1 := by unfold score;rw [(sc v).1,iso];norm_num
  have ans (v) : answer R d ∅ v (rule v)=1 := by
    have hv : rule v (view (trim ∅ d) v R)=1 := (sc v).2.trans (iso v)
    simp [answer,hv]
  have wg (v) : stageWeight P R d ∅ rule v=1 := by
    norm_num [stageWeight,eligibleCore,Eligibility.indicator,Eligibility.core,val,ans]
  constructor
  · simpa [no,val,ans] using mul_nonneg hγ hr
  · simpa [no,wg] using mul_nonneg hE hr
  · intro v
    rw [no,wg]
    exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  · simpa [empty] using mul_nonneg hC hr

theorem ready_probability (R d : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p≤1) {A γ : ℝ} (hA : 0<A) (hγ : 0<γ) :
    ∃ (P : Polynomial ℚ) (E c : ℝ) (h : ℕ), 0<E ∧ 1≤c ∧ ∀ k : ℕ,
    ∃ (C b : ℝ) (s : ℕ), 0<C ∧ 0<b ∧ ∀ {m n ℓ : ℕ} (edge : Fin m → Edge n) (r : ℝ)
      (_ : 0<ℓ) (_ : (m:ℝ)≤A*r) (_ : b*(1+ℓ)^s≤r)
      (rule : (Fin m → Bool) → Fin n → Finset (Edge n) → ℚ) (_ : ∀ z v Q,rule z v Q=0 ∨ rule z v Q=1)
      (_ : ∀ z v,rule z v ∅=1),
      productMean (fun _ : Fin m => sampleCoin p hp') (fun z =>
        if ¬ReferenceReady P R d k ℓ r γ E c h C edge z (rule z) then 1 else 0) ≤
        (3+5*n)*Real.exp (-(ℓ:ℝ)) := by
  classical
  obtain ⟨P,E,b₁,s₁,hE,hb₁,approx⟩ := approximation_on_rank R d p hp hp' hA hγ
  obtain ⟨c,h,hc,cap⟩ := max_weight_confidence P R d p hp hp'
  refine ⟨P,E,c+1,h,hE,by linarith,?_⟩
  intro k
  obtain ⟨D,C,b₂,s₂,hC,hb₂,mom⟩ := moment_on_rank k p hp hp' hA
  refine ⟨C,b₁+b₂,max s₁ s₂,hC,by positivity,?_⟩
  intro m n ℓ edge r hl size gate rule binary iso
  have base : (1:ℝ)≤1+ℓ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have rp : 0<r := lt_of_lt_of_le (by positivity : 0<(b₁+b₂)*(1+(ℓ:ℝ))^(max s₁ s₂)) gate
  by_cases hm : m=0
  · subst m
    have good z := empty_reference P R d k ℓ h r γ E (c+1) C rp.le hγ.le hE.le (by linarith) hC.le edge z (rule z) (iso z)
    simp [good,productMean_explicit]
    positivity
  have g₁ : b₁*(1+(ℓ:ℝ))^s₁≤r := (mul_le_mul (show b₁≤b₁+b₂ by linarith)
    (pow_le_pow_right₀ base (le_max_left _ _)) (by positivity) (by positivity)).trans gate
  have g₂ : b₂*(1+(ℓ:ℝ))^s₂≤r := (mul_le_mul (show b₂≤b₁+b₂ by linarith)
    (pow_le_pow_right₀ base (le_max_right _ _)) (by positivity) (by positivity)).trans gate
  have prob₁ := approx edge r (Nat.pos_of_ne_zero hm) hl size g₁ rule binary
  have prob₂ := cap edge hl rule (fun z v Q => by rcases binary z v Q with h|h <;> rw [h] <;> norm_num)
  have prob₃ := mom edge (Nat.pos_of_ne_zero hm) hl size g₂
  let H := fun z => remaining edge z
  let μ := fun _ : Fin m => sampleCoin p hp'
  let A₁ := fun z => (γ*r ≤ ∑ v,|score P R d (H z) v (rule z v)-answer R d (H z) v (rule z v)|) ∨
    E*r ≤ ∑ v,(score P R d (H z) v (rule z v)-Eligibility.indicator (eligibleCore P R d (H z) (rule z)) v)^2
  let A₂ := fun z => ∃ v,c*(1+ℓ)^h<stageWeight P R d (H z) (rule z) v
  let A₃ := fun z => (∃ v,D*ℓ < (incident (H z) v).card) ∨
    C*r ≤ ∑ v∈active edge z,((1+2*(incidentLabels edge v).card:ℕ):ℝ)^k
  let yes := fun (test : (Fin m → Bool) → Prop) (z : Fin m → Bool) => if test z then (1:ℝ) else 0
  have lift (z : Fin m → Bool) (h₁ : ¬A₁ z) (h₂ : ¬A₂ z) (h₃ : ¬A₃ z) :
      ReferenceReady P R d k ℓ r γ E (c+1) h C edge z (rule z) := by
    refine ⟨(lt_of_not_ge (fun he => h₁ (Or.inl he))).le,?_,?_,(lt_of_not_ge (fun he => h₃ (Or.inr he))).le⟩
    · rw [stageWeight_sq]
      exact (lt_of_not_ge (fun he => h₁ (Or.inr he))).le
    · intro v
      exact (le_of_not_gt (fun hv => h₂ ⟨v,hv⟩)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have union := product_mono μ (f:=fun z => if ¬ReferenceReady P R d k ℓ r γ E (c+1) h C edge z (rule z) then (1:ℝ) else 0)
    (g:=fun z => (yes A₁ z+yes A₂ z)+yes A₃ z) (by
      intro z
      by_cases a : A₁ z <;> by_cases b : A₂ z <;> by_cases c' : A₃ z <;>
        simp only [yes,a,b,c',if_true,if_false] <;> split_ifs <;> try norm_num
      exact absurd (lift z a b c') (by assumption))
  rw [product_add,product_add] at union
  have one : productMean μ (yes A₁) ≤ 2*(1+n)*Real.exp (-(ℓ:ℝ)) := by
    convert! prob₁ using 2
    funext z; dsimp [yes,A₁,H];split_ifs <;> rfl
  have two : productMean μ (yes A₂) ≤ n*Real.exp (-(ℓ:ℝ)) := by
    convert! prob₂ using 2
    funext z; dsimp [yes,A₂,H];split_ifs <;> rfl
  have three : productMean μ (yes A₃) ≤ (1+2*n)*Real.exp (-(ℓ:ℝ)) := by
    convert! prob₃ using 2
    funext z; dsimp [yes,A₃,H];split_ifs <;> rfl
  exact union.trans ((add_le_add (add_le_add one two) three).trans_eq (by ring))

end MatchingPTAS.EndpointSample
