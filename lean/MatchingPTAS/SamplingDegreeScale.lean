import MatchingPTAS.SamplingScaleChoice
import MatchingPTAS.SamplingDyadicScale

/-! The same dyadic cutoff can support the local estimator and the third
interval degree test. Increasing its exponent slows growth of the cutoff
and makes the degree-test exponent large enough. -/
namespace MatchingPTAS.Concentration
open Real

theorem exponent_at_least (R K L : ℕ) {C A : ℝ} (hC : 0<C) (hA : 0<A) :
    ∃ M T : ℕ, L≤M ∧ 0<M ∧ 1≤T ∧ ∀ {t N : ℕ}, T≤t → t^M ≤ N →
      let B := (1+2*t)^R
      let Vb := B*t
      let V := ((N*(1+Vb):ℕ):ℝ)*((((1+B)*((K+1)*(1+Vb)^K):ℕ):ℝ)*(C:ℝ)/
        ((1/(t:ℝ))^K*(1/(t:ℝ))))^2
      2*(N/(A*t))^2/V ≥ Real.sqrt N := by
  obtain ⟨M,T,hM,hT,rule⟩ := one_scale_exponent R K hC hA
  refine ⟨max L M,T,le_max_left _ _,hM.trans_le (le_max_right _ _),hT,fun {t N} ht hn => ?_⟩
  exact rule ht ((Nat.pow_le_pow_right (hT.trans ht) (le_max_right _ _)).trans hn)

/-- With t at least six, one may pay for the constants in the high/low degree
tests by the same exp(-sqrt N) used to control the inverse-weighted score. -/
theorem degree_exponent {N t M : ℕ} (large : 6≤t) (hM : 8≤M) (hN : t^M≤N)
    {d : ℝ} (hd : N/4 ≤ d) :
    sqrt N ≤ (1/(t:ℝ))^2*d/9 := by
  have tpos : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have hn : 0<N := (Nat.pow_pos (show 0<t by omega)).trans_le hN
  have sq : (t:ℝ)^8 ≤ N := by
    exact_mod_cast (Nat.pow_le_pow_right (show 0<t by omega) hM).trans hN
  have root : (t:ℝ)^4 ≤ sqrt N := (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
    (by convert sq using 1; ring)
  have t6 : (6:ℝ)≤t := by exact_mod_cast large
  have t2 : (36:ℝ) ≤ (t:ℝ)^2 := by nlinarith [sq_nonneg ((t:ℝ)-6)]
  have nS := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  have budget : 36*(t:ℝ)^2 ≤ sqrt N := by
    nlinarith only [mul_le_mul_of_nonneg_right t2 (sq_nonneg (t:ℝ)),root]
  have k := mul_le_mul_of_nonneg_right budget (Real.sqrt_nonneg (N:ℝ))
  rw [div_pow,one_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  nlinarith only [hd,k,nS]

end MatchingPTAS.Concentration
