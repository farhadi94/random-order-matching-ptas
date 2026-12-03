import MatchingPTAS.SamplingDyadicScale
import MatchingPTAS.SamplingScaleBudget

/-! A rational choice of the geometric degree scales. Writing the ratio as
an Mth power makes the sum of the dyadic interval probabilities a geometric
series with no real-power rounding. -/
namespace MatchingPTAS.Concentration
open Finset

theorem schedule_ratio {x : ℚ} (hx : 0≤x) (hx' : x≤1) (M : ℕ) :
    (1+x)^M ≤ 1+(2^M-1)*x := by
  induction M with
  | zero => simp
  | succ M ih =>
    have step := mul_le_mul_of_nonneg_right ih (show 0≤1+x by linarith)
    have hm : (1:ℚ)≤2^M := one_le_pow₀ (by norm_num)
    have cap := mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg hx (sub_nonneg.mpr hx'))
    rw [pow_succ,pow_succ]
    linarith only [step,cap]

/-- With a dyadic cutoff and an exact rational geometric schedule, the
sum of all interval rates can be made arbitrarily small by increasing B. -/
theorem training_fraction (M S : ℕ) (B ρ : ℚ) (hM : 0<M) (hB : 0<B) (hρ : 1<ρ)
    (N : ℕ → ℕ) (scale : ∀ i<S, (B*ρ^(S-1-i))^M ≤ (N i:ℚ)) :
    (∑ i∈range S, 1/(dyadicCutoff M (N i):ℝ)) ≤ (2/(B:ℝ))/(1-(1/(ρ:ℝ))) := by
  have br : 0<(B:ℝ) := by exact_mod_cast hB
  have rr : (1:ℝ)<ρ := by exact_mod_cast hρ
  have rp : 0<(ρ:ℝ) := by linarith
  apply LoadTransfer.decreasing_error_sum S _ (2/(B:ℝ)) (1/(ρ:ℝ)) (by positivity) (by positivity) ((div_lt_one rp).mpr rr)
  intro i hi
  have posN : (0:ℚ)<N i := lt_of_lt_of_le (by positivity : 0<(B*ρ^(S-1-i))^M) (scale i hi)
  have gate := (dyadic_bracket hM (by exact_mod_cast posN : 0<N i)).2
  have step : (B*ρ^(S-1-i))^M < (2*(dyadicCutoff M (N i):ℚ))^M :=
    (scale i hi).trans_lt (by exact_mod_cast gate)
  have bc : B*ρ^(S-1-i)<2*(dyadicCutoff M (N i):ℚ) := by
    by_contra! nope
    exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) nope M)) step
  have bc' : (B:ℝ)*(ρ:ℝ)^(S-1-i) ≤ 2*(dyadicCutoff M (N i):ℝ) := by exact_mod_cast bc.le
  have tp : 0<(dyadicCutoff M (N i):ℝ) := by dsimp [dyadicCutoff]; positivity
  rw [div_pow,one_pow,div_mul_div_comm, mul_one,div_le_div_iff₀ tp (by positivity)]
  linarith only [bc']

/-- Small rational changes in the base give any desired upper bound on the
consecutive degree ratio, however large the estimator exponent M. -/
theorem rational_ratio (M : ℕ) (hM : 0<M) {γ : ℚ} (hγ : 0<γ) (hγ' : γ≤1) :
    let ρ := 1+γ/2^M
    1<ρ ∧ 1<ρ^M ∧ ρ^M≤1+γ := by
  intro ρ
  have hp : (0:ℚ)<2^M := by positivity
  have hh : (1:ℚ)≤2^M := one_le_pow₀ (by norm_num)
  have up : γ/2^M≤1 := (div_le_one hp).mpr (hγ'.trans hh)
  have pos : 0<γ/2^M := by positivity
  have more : 1<ρ := by dsimp [ρ]; linarith
  refine ⟨more,one_lt_pow₀ more (Nat.ne_of_gt hM),(schedule_ratio pos.le up M).trans ?_⟩
  have eq : (2:ℚ)^M*(γ/2^M)=γ := by field_simp
  linarith

end MatchingPTAS.Concentration
