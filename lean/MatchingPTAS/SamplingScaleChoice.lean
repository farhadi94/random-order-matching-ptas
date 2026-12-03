import MatchingPTAS.PolynomialBound
import MatchingPTAS.SamplingGraphEstimator
import Mathlib.Analysis.Real.Sqrt

/-! Choosing a sufficiently slow degree scale for the two-interval estimator.
The squared sensitivity is linear in the candidate degree and polynomial in
the local degree cutoff and inverse sampling rate. -/
namespace MatchingPTAS.Concentration
open LocalPatterns

private theorem dominated_by_sqrt (F : ℕ → ℝ) (poly : PolynomialBound F) :
    ∃ M T : ℕ, 0<M ∧ 1 ≤ T ∧ ∀ {t N : ℕ}, T≤t → t^M ≤ N → |F t| ≤ Real.sqrt N := by
  obtain ⟨c,s,hc,cap⟩ := poly
  obtain ⟨T,hT⟩ := exists_nat_gt (c*2^s+1)
  refine ⟨2*(s+1),T,by omega,?_,?_⟩
  · have : 0 < (T:ℝ) := lt_trans (by positivity) hT
    exact Nat.cast_pos.mp this
  · intro t N ht hn
    have coef : c*2^s ≤ (t:ℝ) := le_trans (by linarith) (Nat.cast_le.mpr ht)
    have tpos : 1 ≤ (t:ℝ) := by
      have h₀ := mul_nonneg hc (show (0:ℝ) ≤ 2^s by positivity)
      linarith [show (T:ℝ) ≤ t from Nat.cast_le.mpr ht]
    have cmp : (1+(t:ℝ))^s ≤ (2*t)^s := pow_le_pow_left₀ (by positivity) (by linarith) _
    have step : |F t| ≤ (t:ℝ)^(s+1) := calc
      _ ≤ c*(1+t)^s := cap t
      _ ≤ c*(2*t)^s := mul_le_mul_of_nonneg_left cmp hc
      _ = (c*2^s)*(t:ℝ)^s := by rw [mul_pow]; ring
      _ ≤ _ := by rw [pow_succ,mul_comm _ (t:ℝ)]; exact mul_le_mul_of_nonneg_right coef (by positivity)
    apply step.trans
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
    have hh : ((t^(2*(s+1)):ℕ):ℝ) ≤ N := by exact_mod_cast hn
    push_cast at hh
    simpa [Nat.mul_comm 2 (s+1),pow_mul] using hh

/-- At reference degree t, use sample probability 1/t for both roles. For any
fixed radius, rank, coefficient bound C and load multiplier A, the power M is
chosen before seeing the stream. An unscaled deviation N/(A t) then has failure
at most 2 exp(-sqrt N) on candidate graphs of maximum incident degree N. -/
theorem one_scale_exponent (R K : ℕ) {C A : ℝ} (hC : 0<C) (hA : 0<A) :
    ∃ M T : ℕ, 0<M ∧ 1≤T ∧ ∀ {t N : ℕ}, T≤t → t^M ≤ N →
      let B := (1+2*t)^R
      let Vb := B*t
      let V := ((N*(1+Vb):ℕ):ℝ)*((((1+B)*((K+1)*(1+Vb)^K):ℕ):ℝ)*C/
        ((1/(t:ℝ))^K*(1/(t:ℝ))))^2
      2*(N/(A*t))^2/V ≥ Real.sqrt N := by
  let B := fun t : ℕ => (1+2*(t:ℝ))^R
  let Vb := fun t : ℕ => B t*t
  let L := fun t : ℕ => (1+Vb t)*(((1+B t)*((K+1:ℕ)*(1+Vb t)^K)*C)*(t:ℝ)^(K+1))^2
  have bpoly : PolynomialBound B := ((PolynomialBound.const 1).add
    ((PolynomialBound.const 2).mul PolynomialBound.argument)).pow R
  have v := bpoly.mul PolynomialBound.argument
  have one : PolynomialBound (fun k => 1+Vb k) := (PolynomialBound.const 1).add v
  have lp : PolynomialBound L := one.mul ((((((PolynomialBound.const 1).add bpoly).mul
    ((PolynomialBound.const _).mul (one.pow K))).mul (PolynomialBound.const C)).mul
      (PolynomialBound.argument.pow (K+1))).pow 2)
  let F := fun t : ℕ => A^2*(t:ℝ)^2*L t
  have fpoly : PolynomialBound F := ((PolynomialBound.const (A^2)).mul (PolynomialBound.argument.pow 2)).mul lp
  obtain ⟨M,T,hM,hT,budget⟩ := dominated_by_sqrt F fpoly
  refine ⟨M,T,hM,hT,fun {t N} ht hn => ?_⟩
  intro B' Vb' V
  have ht0 : 0<t := by omega
  have htR : 0<(t:ℝ) := Nat.cast_pos.mpr ht0
  have npos : 0<N := (Nat.pow_pos ht0).trans_le hn
  have hnR : 0<(N:ℝ) := Nat.cast_pos.mpr npos
  have lpos : 0<L t := by dsimp [L,Vb,B]; positivity
  have hv : V = (N:ℝ)*L t := by
    dsimp [V,B',Vb',L,Vb,B]
    push_cast
    simp only [div_pow,one_pow,pow_succ]
    field_simp
  have small := (le_abs_self (F t)).trans (budget ht hn)
  have hsq := Real.sq_sqrt hnR.le
  have step := mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg (N:ℝ))
  rw [hv,ge_iff_le, le_div_iff₀ (mul_pos hnR lpos),div_pow]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  dsimp [F] at step
  nlinarith only [mul_le_mul_of_nonneg_right step hnR.le,hsq,
    mul_nonneg hnR.le (sub_nonneg.mpr (show (Real.sqrt N)^2 ≤ N from hsq.le)),sq_nonneg (N:ℝ)]

end MatchingPTAS.Concentration
