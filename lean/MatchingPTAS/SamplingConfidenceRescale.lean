import MatchingPTAS.SamplingLargeRank

/-! A per-call confidence exponent absorbs all graph-size factors. -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset Real
open scoped NNReal Classical

private theorem stage_coefficient (g : Design) :
    ∃j : ℕ,∀n : ℕ,4+5*(n:ℝ)+(g.stages n:ℝ)*(5+4*n)≤j*(1+n)^2 := by
  let k := max 1 ⌈2*g.A/(g.ratio-1)⌉₊
  let a := g.k*(1+k)
  refine ⟨9+9*a,?_⟩
  intro n
  have rate : 2*g.A/(g.ratio-1)≤(k:ℚ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have one : 1≤k := le_max_left _ _
  have top : g.top n≤k*n := by
    apply max_le
    · simpa only [one_mul] using Nat.mul_le_mul_right n one
    · apply Nat.ceil_le.mpr
      push_cast
      calc 2*g.A*n/(g.ratio-1)=(2*g.A/(g.ratio-1))*n := by ring
           _≤_ := mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg _)
  have count : g.stages n≤a*(1+n) := by
    unfold Design.stages
    dsimp only [a]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.log_le_self 2 (g.top n)])
  have cr : (g.stages n:ℝ)≤(a:ℝ)*(1+n) := by exact_mod_cast count
  push_cast
  have nn : (0:ℝ)≤n := Nat.cast_nonneg _
  have h : (g.stages n:ℝ)*(5+4*n)≤(a:ℝ)*(1+n)*(5+4*n) := mul_le_mul_of_nonneg_right cr (by positivity)
  nlinarith only [h,nn,Nat.cast_nonneg (α:=ℝ) a,sq_nonneg (n:ℝ),mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) nn,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (sq_nonneg (n:ℝ))]

private theorem temporal_confidence (g : Design) (κ b : ℝ) (kpos : 0<κ) (bpos : 0<b) (s : ℕ) :
    ∃(B : ℝ)(e : ℕ),0<B ∧ ∀n r ℓ : ℕ, 1+(n:ℝ)≤exp ℓ → B*(1+ℓ)^e≤r →
    ∃t : ℕ,0<t ∧ b*(1+t)^s≤r ∧
      (4+5*(n:ℝ)+(g.stages n:ℝ)*(5+4*n))*exp (-(t:ℝ))+
      (exp (-κ^2*r)+exp (-(r:ℝ)))≤exp (-(ℓ:ℝ)) := by
  obtain ⟨j,coef⟩ := stage_coefficient g
  let B := b*((j:ℝ)+10)^s+4/κ^2+4
  refine ⟨B,max s 1,by dsimp only [B]; positivity,?_⟩
  intro n r ℓ logN hr
  let t := j+3*ℓ+4
  have ee : (1:ℝ)≤1+ℓ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have rt : (1:ℝ)+t≤((j:ℝ)+10)*(1+ℓ) := by
    dsimp [t];push_cast;nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) ℓ)]
  have rs : (1+(ℓ:ℝ))^s≤(1+(ℓ:ℝ))^max s 1 := pow_le_pow_right₀ ee (le_max_left _ _)
  have rl : 1+(ℓ:ℝ)≤(1+(ℓ:ℝ))^max s 1 := by simpa only [pow_one] using pow_le_pow_right₀ ee (le_max_right s 1)
  have rb : b*(1+(t:ℝ))^s≤r := calc
    _≤b*(((j:ℝ)+10)*(1+ℓ))^s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) rt _) bpos.le
    _≤B*(1+ℓ)^max s 1 := by
      rw [mul_pow,←mul_assoc];apply mul_le_mul _ rs (by positivity) (by dsimp only [B];positivity)
      dsimp only [B];linarith [show 0≤4/κ^2 by positivity]
    _≤_ := hr
  have h (x : ℝ) (hx : 0≤x) (bound : x≤B) : x*(1+ℓ)≤r :=
    (mul_le_mul bound rl (by positivity) (hx.trans bound)).trans hr
  have h₁ := h 4 (by norm_num) (by dsimp [B];linarith [show 0≤b*((j:ℝ)+10)^s by positivity,show 0≤4/κ^2 by positivity])
  have h₂ := h (4/κ^2) (by positivity) (by dsimp [B];linarith [show 0≤b*((j:ℝ)+10)^s by positivity])
  have id : κ^2*(4/κ^2)=4 := by field_simp
  have rr : ℓ+2≤(r:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) ℓ]
  have kr : ℓ+2≤κ^2*r := by
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg κ),congrArg (fun a:ℝ=>a*(1+ℓ)) id,Nat.cast_nonneg (α:=ℝ) ℓ]
  have fact : (4+5*(n:ℝ)+(g.stages n:ℝ)*(5+4*n))*exp (-(t:ℝ))≤exp (-(ℓ:ℝ)-2) := calc
    _≤(exp j*(exp ℓ*exp ℓ))*exp (-(t:ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      apply (coef n).trans
      rw [sq]
      exact mul_le_mul (le_trans (by linarith : (j:ℝ)≤(j:ℝ)+1) (add_one_le_exp _)) (mul_le_mul logN logN (by positivity) (exp_pos _).le) (by positivity) (exp_pos _).le
    _≤_ := by rw [←exp_add,←exp_add,←exp_add];apply exp_le_exp.mpr;dsimp [t];push_cast;linarith
  have unit : 3*exp (-(ℓ:ℝ)-2)≤exp (-(ℓ:ℝ)) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2:ℝ)) (exp_pos (-(ℓ:ℝ)-2)).le
    rw [←exp_add] at h
    rw [show (2:ℝ)+1=3 by norm_num,show (2:ℝ)+(-(ℓ:ℝ)-2)=-(ℓ:ℝ) by ring] at h
    exact h
  refine ⟨t,by dsimp [t];omega,rb,?_⟩
  have p := exp_le_exp.mpr (by linarith only [rr] : -(r:ℝ)≤-(ℓ:ℝ)-2)
  have q := exp_le_exp.mpr (by linarith only [kr] : -κ^2*r≤-(ℓ:ℝ)-2)
  linarith only [fact,unit,p,q]

theorem confidence_acquisition (R d : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p≤1) (F : ℝ) (hF : 0<F)
    (κ : ℚ) (hk : 0<κ) (ks : κ≤1/16) (rare : (p:ℝ)≤(κ:ℝ)/16) :
    ∃(g : Design)(B : ℝ)(s : ℕ),0<B ∧ DesignValid g F κ ∧ ∀{n m u v ℓ : ℕ} (e : Labels n m u v)
    (G P : Finset (Edge n)), Feasible G P → (∀Q,Feasible G Q→Q.card≤P.card) →
    e.J⊆G → (u:ℝ)≤F*P.card → 1+(n:ℝ)≤exp ℓ → B*(1+ℓ)^s≤P.card →
    ∀(rule : (Fin u→Bool)→Fin n→Finset (Edge n)→ℚ), (∀z w Q,rule z w Q=0 ∨ rule z w Q=1) → (∀z w,rule z w ∅=1) →
    designRisk g e R d G P.card κ p hp' F rule≤exp (-(ℓ:ℝ)) := by
  obtain ⟨g,b,s,hb,valid,law⟩ := large_rank_acquisition_with_design R d p hp hp' F hF κ hk ks rare
  obtain ⟨B,a,good,bound⟩ := temporal_confidence g κ b (by exact_mod_cast hk) hb s
  refine ⟨g,B,a,good,valid,?_⟩
  intro n m u v ℓ e G P feas best sub sparse logN rank rule bin iso
  obtain ⟨t,positive,gate,prob⟩ := bound n P.card ℓ logN rank
  exact (law e G P feas best sub sparse positive gate rule bin iso).2.trans prob

end MatchingPTAS.Acquisition
