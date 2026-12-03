import MatchingPTAS.PatternSurrogate

/-! A logarithmic truncation of original degrees and a polynomial lower bound
on the matching number give exponentially small error in the confidence
parameter. The constants are independent of the input graph. -/
namespace MatchingPTAS.EndpointSample
open Real

theorem reference_confidence {p A γ c : ℝ} (hp : 0<p) (hp' : p≤1) (hA : 0<A)
    (hγ : 0<γ) (hc : 0<c) (s : ℕ) :
    ∃ (h : ℕ) (b : ℝ), 0<b ∧ ∀ {ℓ m : ℕ} {r : ℝ}, 0<ℓ → 0<m →
      (m:ℝ)≤A*r → b*(1+ℓ)^(2*s+1)≤r →
      let D := h*ℓ
      (1-p)^(D+1) ≤ exp (-(ℓ:ℝ)) ∧
      exp (-2*(γ*r)^2/(m*(2*(c*(1+D)^s))^2)) ≤ exp (-(ℓ:ℝ)) := by
  obtain ⟨h,hh⟩ := exists_nat_gt (1/p)
  let C := c*((h:ℝ)+1)^s
  have cpos : 0<C := by dsimp [C]; positivity
  let b := 2*A*C^2/γ^2
  have bpos : 0<b := by dsimp [b]; positivity
  refine ⟨h,b,bpos,fun {ℓ m r} hl hm mcap gate => ?_⟩
  intro D
  have rpos : 0<r := lt_of_lt_of_le (by positivity : 0<b*(1+(ℓ:ℝ))^(2*s+1)) gate
  have hg : 1 ≤ (h:ℝ)*p := (div_le_iff₀ hp).mp hh.le
  have lpos : (0:ℝ)<ℓ := Nat.cast_pos.mpr hl
  have mpos : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have dd : (D:ℝ) = h*(ℓ:ℝ) := by dsimp [D]; norm_cast
  have en : 0 ≤ 1-p := sub_nonneg.mpr hp'
  constructor
  · calc
      _ ≤ (exp (-p))^(D+1) := pow_le_pow_left₀ en (by linarith [add_one_le_exp (-p)]) _
      _ ≤ _ := by
        rw [← exp_nat_mul]
        apply exp_le_exp.mpr
        push_cast; rw [dd]
        nlinarith only [mul_le_mul_of_nonneg_right hg lpos.le,hp]
  · have cut : c*(1+(D:ℝ))^s ≤ C*(1+ℓ)^s := by
      dsimp [C]; rw [mul_assoc,← mul_pow,dd]
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply pow_le_pow_left₀ (by positivity)
      nlinarith only [Nat.cast_nonneg (α:=ℝ) h,lpos]
    have den : 0<(m:ℝ)*(2*(c*(1+D)^s))^2 := by positivity
    apply exp_le_exp.mpr
    rw [div_le_iff₀ den]
    simp only [neg_mul,neg_le_neg_iff]
    have hden : (m:ℝ)*(2*(c*(1+D)^s))^2 ≤ (A*r)*(2*(C*(1+ℓ)^s))^2 :=
      mul_le_mul mcap (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left cut (by norm_num)) _)
        (sq_nonneg _) (by positivity)
    have based : 2*A*C^2*(1+(ℓ:ℝ))^(2*s+1) ≤ r*γ^2 := by
      dsimp [b] at gate
      rwa [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at gate
    have larger := mul_le_mul_of_nonneg_left based (show 0 ≤ 2*r by positivity)
    have poweq : (1+(ℓ:ℝ))^(2*s+1) = ((1+(ℓ:ℝ))^s)^2*(1+ℓ) := by
      rw [pow_succ (1+(ℓ:ℝ)) (2*s), Nat.mul_comm 2 s, pow_mul]
    rw [poweq] at larger
    have extra : 0 ≤ (2*r)*((2*A*C^2)*(((1+(ℓ:ℝ))^s)^2)) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hden lpos.le,larger,extra]

end MatchingPTAS.EndpointSample
