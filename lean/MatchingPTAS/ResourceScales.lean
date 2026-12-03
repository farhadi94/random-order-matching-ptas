import MatchingPTAS.ResourcePrecision
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! # Exact geometric degree scales and finite dyadic interval arithmetic -/
namespace MatchingPTAS.Resources

/-- For θ=p/q, D_i=X/(1+θ)^i has this unreduced rational representation. -/
def degreeScale (X p q i : ℕ) : ℚ := ((X*q^i:ℕ):ℚ)/((q+p)^i:ℕ)

theorem degreeScale_formula (X p q i : ℕ) (hq : 0<q) :
    degreeScale X p q i = (X:ℚ)/(1+(p:ℚ)/q)^i := by
  have nz : (q:ℚ)≠0 := Nat.cast_ne_zero.mpr hq.ne'
  have eq : (1:ℚ)+p/q = ((q:ℚ)+p)/q := by field_simp
  rw [eq,div_pow];simp [degreeScale,div_div_eq_mul_div]

theorem degreeScale_width {X p q i b c : ℕ} (hX : X≤2^b) (hpq : q+p≤2^c) :
    X*q^i ≤ 2^(b+c*i) ∧ (q+p)^i≤2^(c*i) := by
  have qsmall : q≤2^c := (Nat.le_add_right _ _).trans hpq
  rw [pow_add,pow_mul]
  exact ⟨Nat.mul_le_mul hX (Nat.pow_le_pow_left qsmall i),Nat.pow_le_pow_left hpq i⟩

private theorem gain_power (x : ℚ) (hx : 0≤x) (t : ℕ) : 1+t*x ≤ (1+x)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,Nat.cast_succ]
    have b := mul_le_mul_of_nonneg_right ih (by linarith : 0≤1+x)
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg t) hx) hx]

/-- In at most q(log₂ X+1) stages the rational scale falls below one.
Any cutoff D_*≥1 therefore terminates by this fixed logarithmic bound. -/
theorem bounded_stage_count (X p q : ℕ) (hp : 0<p) (hq : 0<q) :
    degreeScale X p q (q*(Nat.log 2 X+1)) ≤ 1 := by
  let t:=Nat.log 2 X+1
  let θ := (p:ℚ)/q
  have nz : (q:ℚ)≠0 := Nat.cast_ne_zero.mpr hq.ne'
  have pp : (1:ℚ)≤p := by exact_mod_cast hp
  have pos : 0≤θ := by dsimp [θ];positivity
  have mul : (q:ℚ)*θ = p := by dsimp [θ];field_simp
  have twice : (2:ℚ) ≤ (1+θ)^q := by linarith [gain_power θ pos q]
  have dominates : (2:ℚ)^t≤((1+θ)^q)^t := pow_le_pow_left₀ (by norm_num) twice _
  have small : (X:ℚ) ≤ (2:ℚ)^t := by exact_mod_cast (Nat.lt_pow_succ_log_self (b:=2) (by decide) X).le
  rw [degreeScale_formula _ _ _ _ hq]
  apply (div_le_one (by positivity : (0:ℚ)<(1+(p:ℚ)/q)^(q*(Nat.log 2 X+1)))).mpr
  simpa only [θ,t,pow_mul] using small.trans dominates

/-- A numerator/denominator comparison suffices to choose a dyadic rate at
scale g=1/K. There is no evaluation of real powers in the implementation. -/
theorem dyadic_interval {u v b K : ℕ} (_positive : 0<v) (bounds : u≤2^b*v) (pK : 0<K) :
    ∃j≤b, u≤2^(j*K)*v ∧ (j=0 ∨ 2^((j-1)*K)*v<u) := by
  have exp : b≤b*K := by simpa using Nat.mul_le_mul_left b pK
  have final : u≤2^(b*K)*v := bounds.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) exp))
  let ex : ∃j,u≤2^(j*K)*v := ⟨b,final⟩
  let j:=Nat.find ex
  refine ⟨j,Nat.find_min' ex final,Nat.find_spec ex,?_⟩
  by_cases zero : j=0
  · exact .inl zero
  · exact .inr (Nat.lt_of_not_ge (Nat.find_min ex (by omega : j-1<j)))

/-- The remaining-time fraction across a realized schedule is a product of
the individual rational survival factors. Their bit widths add. -/
theorem boundary_product (u d : ℕ→ℕ) (s b : ℕ) (bound : ∀i<s,u i≤d i ∧ d i≤2^b) :
    (∏i∈Finset.range s,u i)≤(∏i∈Finset.range s,d i) ∧
    (∏i∈Finset.range s,d i)≤2^(b*s) := by
  refine ⟨Finset.prod_le_prod' (fun i hi => (bound i (Finset.mem_range.mp hi)).1),?_⟩
  calc
    _ ≤ ∏ _i∈Finset.range s,2^b := Finset.prod_le_prod' (fun i hi => (bound i (Finset.mem_range.mp hi)).2)
    _ = _ := by simp [pow_mul]

end MatchingPTAS.Resources
