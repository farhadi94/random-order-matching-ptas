import MatchingPTAS.SamplingScaleConfidence

/-! The stage concentration denominator at the moderate degrees is polynomial
in the accuracy logarithm. This uses only the actual number of relevant physical
edges, so the required lower bound is on the matching number. -/
namespace MatchingPTAS.Concentration
open LocalPatterns

theorem moderate_scale (R j h : ℕ) {E c : ℝ} (he : 0<E) (_hc : 0<c) :
    ∃ (b : ℝ) (s : ℕ), 0<b ∧ ∀ (ℓ N B m : ℕ) {r W : ℝ}, 0<ℓ → 0<N → N ≤ ℓ^2 →
      B ≤ (1+2*N)^R → 0<m → (m:ℝ) ≤ E*r*N → 0<W → W ≤ c*(1+ℓ)^h →
      b*(1+ℓ)^s ≤ r →
      Real.exp (-2*(r/(2*(N:ℝ)^j))^2 / (m*(((2+B*N:ℕ):ℝ)*W)^2)) ≤ Real.exp (-(ℓ:ℝ)) := by
  let X := fun k : ℕ => (k:ℝ)^2
  let Q := fun k : ℕ => 2+(1+2*X k)^R*X k
  let U := fun k : ℕ => c*(1+(k:ℝ))^h
  let F := fun k : ℕ => (2*E)*k*(X k)^(2*j+1)*(Q k*U k)^2
  have px : PolynomialBound X := PolynomialBound.argument.pow 2
  have pq : PolynomialBound Q := (PolynomialBound.const 2).add
    (( (PolynomialBound.const 1).add ((PolynomialBound.const 2).mul px) |>.pow R).mul px)
  have pu : PolynomialBound U := (PolynomialBound.const c).mul (((PolynomialBound.const 1).add PolynomialBound.argument).pow h)
  have pf : PolynomialBound F := (((PolynomialBound.const _).mul PolynomialBound.argument).mul (px.pow _)).mul ((pq.mul pu).pow 2)
  obtain ⟨b,s,hb,bound⟩ := pf
  refine ⟨b+1,s,by linarith,?_⟩
  intro ℓ N B m r W hℓ hN nsmall hB hm mcap hW wcap hr
  have npos : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have lpos : (0:ℝ)<ℓ := Nat.cast_pos.mpr hℓ
  have mpos : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have nX : (N:ℝ) ≤ X ℓ := by dsimp [X]; exact_mod_cast nsmall
  have xpos : 0 ≤ X ℓ := by dsimp [X]; positivity
  have bcap : (B:ℝ) ≤ (1+2*X ℓ)^R := by
    have BN : (B:ℝ) ≤ (1+2*(N:ℝ))^R := by exact_mod_cast hB
    exact BN.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have qcap : (((2+B*N:ℕ):ℝ)*W) ≤ Q ℓ*U ℓ := by
    refine mul_le_mul ?_ wcap hW.le ?_
    · push_cast; dsimp [Q]
      linarith only [mul_le_mul bcap nX npos.le (by positivity : (0:ℝ) ≤ (1+2*X ℓ)^R)]
    · dsimp [Q]; positivity
  have qpos : 0<((2+B*N:ℕ):ℝ)*W := by positivity
  have fbound : F ℓ ≤ r := (le_abs_self _).trans ((bound ℓ).trans
    ((mul_le_mul_of_nonneg_right (show b ≤ b+1 by linarith) (by positivity)).trans hr))
  have rpos : 0<r := lt_of_lt_of_le (by positivity : 0<(b+1)*(1+(ℓ:ℝ))^s) hr
  have coeff : 2*E*ℓ*(N:ℝ)^(2*j+1)*((((2+B*N:ℕ):ℝ)*W)^2) ≤ r := by
    refine le_trans ?_ fbound
    apply mul_le_mul _ (pow_le_pow_left₀ qpos.le qcap 2) (sq_nonneg _) (by dsimp [X]; positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ npos.le nX _) (by positivity)
  have denom : 0<(m:ℝ)*((((2+B*N:ℕ):ℝ)*W)^2) := by positivity
  apply Real.exp_le_exp.mpr
  rw [div_le_iff₀ denom,div_pow]
  simp only [neg_mul,neg_le_neg_iff]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have first := mul_le_mul_of_nonneg_right mcap
    (show 0≤(ℓ:ℝ)*((((2+B*N:ℕ):ℝ)*W)^2)*(2*(N:ℝ)^j)^2 by positivity)
  have second := mul_le_mul_of_nonneg_left coeff (show 0 ≤ 2*r by positivity)
  rw [pow_succ, Nat.mul_comm 2 j, pow_mul] at second
  nlinarith only [first,second]

end MatchingPTAS.Concentration
