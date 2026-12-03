import MatchingPTAS.SamplingGeometricRates
import MatchingPTAS.TrainingGeometry

/-! # The cumulative estimates on the physical rational schedule -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration

/-- Use the same exact geometric progression even after the last real stage.
Only indices through N are read by the driver. -/
def physicalSize (A D₀ h : ℚ) (i : ℕ) := (A/D₀)*h^i

theorem size_schedule (A D₀ h : ℚ) (i : ℕ) :
    (physicalSize A D₀ h i:ℝ) = (physicalSize A D₀ h 0:ℝ)+((h:ℝ)-1)*prefixLoad (fun i => (physicalSize A D₀ h i:ℝ)) i := by
  induction i with
  | zero => simp [prefixLoad]
  | succ i ih =>
    have step : (physicalSize A D₀ h (i+1):ℝ) = (h:ℝ)*(physicalSize A D₀ h i:ℝ) := by
      simp only [physicalSize,pow_succ]; push_cast; ring
    rw [step,show prefixLoad (fun i => (physicalSize A D₀ h i:ℝ)) (i+1) =
      prefixLoad (fun i => (physicalSize A D₀ h i:ℝ)) i+(physicalSize A D₀ h i:ℝ) from sum_range_succ _ _]
    linarith only [ih]

theorem size_at_stage (A h : ℚ) (D : ℕ → ℚ) (S : ℕ) (hd : ∀ i ≤ S, 0<D i) (hh : 0<h)
    (step : ∀ i<S, D i=h*D (i+1)) (i : ℕ) (hi : i≤S) :
    physicalSize A (D 0) h i = A/D i := by
  induction i with
  | zero => simp [physicalSize]
  | succ i ih =>
    have prev := ih (by omega)
    have up := step i (by omega)
    change A/D 0*h^(i+1)=_
    rw [pow_succ,← mul_assoc,← show physicalSize A (D 0) h i=A/D 0*h^i from rfl,prev,up]
    field_simp [hh.ne',(hd _ hi).ne']

theorem size_relative (A D₀ h : ℚ) (hp : 0<h) (i j : ℕ) (hij : i≤j) :
    (physicalSize A D₀ h i:ℝ)=(physicalSize A D₀ h j:ℝ)*(1/(h:ℝ))^(j-i) := by
  have e := pow_add (h:ℝ) i (j-i)
  rw [Nat.add_sub_of_le hij] at e
  have pos : (h:ℝ)≠0 := by exact_mod_cast hp.ne'
  unfold physicalSize; push_cast
  rw [e,div_pow,one_pow]; field_simp

/-- The original rational cutoff, its ceiling for the first-failure estimate,
the integer for the probability law, and all four contributions to the
cumulative error bound. -/
theorem rounded_stage (M S i j : ℕ) (B ρ A : ℚ) (r H : ℝ)
    (hb : 1≤B) (hρ : 1<ρ) (hM : 0<M) (hj : 0<j) (hA : 0<A)
    (hr : 0≤r) (hH : 0≤H) :
    let D := horizonDegree M S B ρ i
    let K := degreeBound D
    let x := 1/(ρ:ℝ)
    let z := x^(S-1-i)/(B:ℝ)
    let a := (A:ℝ)/(D:ℝ)
    let low := r/(K:ℝ)^j
    let cost := H*r/(K:ℝ)^j
    let tail := r/(K:ℝ)^(2*j)
    let tol := a*((K:ℝ)/((A:ℝ)*dyadicCutoff M K))
    1≤(D:ℝ) ∧ 0≤a*⌈D⌉₊ ∧ a*⌈D⌉₊≤2*(A:ℝ) ∧
    low≤r*z ∧ cost≤H*r*z ∧ a*tail≤(A:ℝ)*r*z ∧ tol≤8*z := by
  intro D K x z a low cost tail tol
  have base : 1≤B*ρ^(S-1-i) := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hρ.le)
  have d1 : 1≤ D := one_le_pow₀ base
  have dp : 0<D := zero_lt_one.trans_le d1
  have ce := Nat.le_ceil D
  have ce' := Nat.ceil_lt_add_one dp.le
  have ceilBound : (⌈D⌉₊:ℚ)≤2*D := by linarith
  have k : (K:ℚ)=2*⌈D⌉₊ := by simp [K,degreeBound]
  have dk : D≤(K:ℚ) := by rw [k]; linarith
  have kd : (K:ℚ)≤4*D := by rw [k]; linarith
  have h := scale_envelopes S i M j K B ρ D hb hρ hM hj rfl dk kd
  have h₂ := scale_envelopes S i M (2*j) K B ρ D hb hρ hM (by omega) rfl dk kd
  have v : (1/(B:ℝ))*x^(S-1-i)=z := by unfold z; ring
  have zz : 0≤z := by dsimp [z,x]; positivity
  have dr : 0<(D:ℝ) := by exact_mod_cast dp
  have ar : (0:ℝ)<A := by exact_mod_cast hA
  have t := Nat.cast_nonneg (dyadicCutoff M K) (α:=ℝ)
  have tp : (0:ℝ)<dyadicCutoff M K := by unfold dyadicCutoff; positivity
  have ceilR : (⌈D⌉₊:ℝ)≤2*(D:ℝ) := by exact_mod_cast ceilBound
  have aCap : a≤(A:ℝ) := (div_le_iff₀ dr).mpr (le_mul_of_one_le_right ar.le h.1)
  have tailB : tail≤r*z := by
    unfold tail; rw [div_eq_mul_one_div r]; exact mul_le_mul_of_nonneg_left (h₂.2.1.trans_eq v) hr
  refine ⟨h.1,mul_nonneg (div_nonneg ar.le dr.le) (Nat.cast_nonneg _),?_,?_,?_,?_,?_⟩
  · unfold a; rw [div_mul_eq_mul_div,div_le_iff₀ dr]
    nlinarith only [mul_le_mul_of_nonneg_left ceilR ar.le]
  · unfold low; rw [div_eq_mul_one_div r]; exact mul_le_mul_of_nonneg_left (h.2.1.trans_eq v) hr
  · unfold cost; rw [div_eq_mul_one_div (H*r)]; exact mul_le_mul_of_nonneg_left (h.2.1.trans_eq v) (mul_nonneg hH hr)
  · exact (mul_le_mul aCap tailB (by dsimp [tail];positivity) ar.le).trans_eq (by ring)
  · have eq : tol = (K:ℝ)/((D:ℝ)*dyadicCutoff M K) := by dsimp [tol,a]; field_simp
    rw [eq]
    apply h.2.2.trans_eq; dsimp [z,x]; ring

end MatchingPTAS.Acquisition
