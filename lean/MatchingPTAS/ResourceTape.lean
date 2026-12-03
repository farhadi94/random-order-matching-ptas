import MatchingPTAS.ResourceBinomial
import Mathlib.Algebra.BigOperators.Fin

/-! # Fair-bit implementation and adaptive global timeout accounting -/
noncomputable section
namespace MatchingPTAS.Resources
open Concentration

/-- Encoding k fair binary digits as a machine word gives the exact uniform law. -/
theorem fair_binary_word (k : ℕ) :
    (PMF.uniformOfFintype (Fin k → Fin 2)).map finFunctionFinEquiv =
      PMF.uniformOfFintype (Fin (2^k)) := by
  apply PMF.ext; intro b
  simp only [PMF.map_apply,PMF.uniformOfFintype_apply]
  rw [tsum_eq_single (finFunctionFinEquiv.symm b)]
  · simp
  · intro r hn
    have hne : b ≠ finFunctionFinEquiv r := fun e => hn (finFunctionFinEquiv.injective (e.symm.trans (Equiv.apply_symm_apply _ _).symm))
    simp [hne]

/-- The precision envelope uses no more than the original denominator width. -/
theorem wordBits_le {d b : ℕ} (fit : d≤2^b) : wordBits d ≤ b := by
  by_cases small : d≤1
  · simp [wordBits,small]
  · simp only [wordBits,small,if_false]
    by_contra! high
    have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b≤Nat.log 2 (d-1))
    have bound := Nat.pow_log_le_self 2 (by omega : d-1≠0)
    omega

/-- A finite decision tree describes adaptive coin requests exactly: the
next rational bias may depend on every successful answer so far. -/
inductive CoinPlan (A : Type*) : ℕ → Type _
  | done {N : ℕ} (answer : A) : CoinPlan A N
  | request {N : ℕ} (a d : ℕ) (ha : a≤d) (hd : 0<d) (next : Bool→CoinPlan A N) : CoinPlan A (N+1)

namespace CoinPlan
variable {A : Type*}

def exactMean {N : ℕ} (tree : CoinPlan A N) (f : A → ℝ) : ℝ :=
  match tree with
  | .done x => f x
  | .request a d _ _ next =>
    let p := (a:ℝ)/d
    p*exactMean (next true) f + (1-p)*exactMean (next false) f

/-- On timeout return an explicit failure, scored zero. Each executed node
uses the concrete capped retry loop and fresh fair binary words. -/
def cappedMean {N : ℕ} (tree : CoinPlan A N) (t : ℕ) (f : A → ℝ) : ℝ :=
  match tree with
  | .done x => f x
  | .request a d _ _ next =>
    let U := 2^wordBits d
    productMean (fun _ : Fin t => PMF.uniformOfFintype (Fin U)) (fun tape =>
      match draw a d U t tape with
      | none => 0
      | some b => cappedMean (next b) t f)

theorem exact_bounds {N : ℕ} (tree : CoinPlan A N) (f : A→ℝ) (range : ∀ x, 0≤f x ∧ f x≤1) :
    0≤ exactMean tree f ∧ exactMean tree f ≤ 1 := by
  induction tree with
  | done x => exact range x
  | request a d ha hd next ih =>
    let p := (a:ℝ)/d
    have p0 : 0≤p := by dsimp [p]; positivity
    have p1 : p≤1 := by apply (div_le_one (by exact_mod_cast hd : 0<(d:ℝ))).mpr; exact_mod_cast ha
    change 0≤p*_+(1-p)*_ ∧ _≤1
    constructor
    · exact add_nonneg (mul_nonneg p0 (ih true).1) (mul_nonneg (sub_nonneg.mpr p1) (ih false).1)
    · change p*exactMean (next true) f+(1-p)*exactMean (next false) f ≤ 1
      nlinarith [mul_le_mul_of_nonneg_left (ih true).2 p0, mul_le_mul_of_nonneg_left (ih false).2 (sub_nonneg.mpr p1)]

/-- The error for any bounded payoff (in particular any success event)
is at most N·2^{-t}, uniformly over all adaptive denominators. -/
theorem adaptive_timeout {N : ℕ} (tree : CoinPlan A N) (t : ℕ) (f : A→ℝ)
    (range : ∀ x, 0≤f x ∧ f x≤1) :
    0≤cappedMean tree t f ∧ cappedMean tree t f ≤ exactMean tree f ∧
      exactMean tree f - N*(1/2:ℝ)^t ≤ cappedMean tree t f := by
  induction tree with
  | done x => exact ⟨(range x).1,le_rfl,by dsimp [exactMean,cappedMean]; nlinarith [show (0:ℝ)≤(1/2:ℝ)^t by positivity]⟩
  | @request N a d ha hd next ih =>
    let U := 2^wordBits d
    have hU : 0 < U := pow_pos (by decide) _
    let : NeZero U := ⟨hU.ne'⟩
    let p := (a:ℝ)/d
    let bad := (((U:ℝ)-d)/U)^t
    let avg := p*cappedMean (next true) t f + (1-p)*cappedMean (next false) t f
    let ideal := p*exactMean (next true) f + (1-p)*exactMean (next false) f
    have ⟨lo,hi⟩ := wordBounds d hd
    let F : Option Bool→ℝ := fun b => match b with | none => 0 | some bit => cappedMean (next bit) t f
    have law := draw_law a d U ha lo hd t F
    have repr : cappedMean (.request a d ha hd next) t f = (1-bad)*avg := by
      rw [cappedMean]
      change productMean (fun _ : Fin t => PMF.uniformOfFintype (Fin U)) (fun z => F (draw a d U t z)) = _
      rw [law]; dsimp [bad,avg,p,F]
      have d0 : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
      field_simp; ring
    have posU : (0:ℝ)<U := Nat.cast_pos.mpr hU
    have b0 : 0≤bad := pow_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast lo)) posU.le) _
    have bb : bad ≤ (1/2:ℝ)^t := by
      apply pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (by exact_mod_cast lo)) posU.le)
      apply (div_le_iff₀ posU).mpr
      have hi' : (U:ℝ) ≤ 2*d := by exact_mod_cast hi
      linarith
    have b1 : bad≤1 := bb.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have p0 : 0≤p := by dsimp [p]; positivity
    have p1 : p≤1 := by apply (div_le_one (by exact_mod_cast hd : 0<(d:ℝ))).mpr; exact_mod_cast ha
    have avg0 : 0≤avg := add_nonneg (mul_nonneg p0 (ih true).1) (mul_nonneg (sub_nonneg.mpr p1) (ih false).1)
    have avgUpper : avg ≤ ideal := add_le_add (mul_le_mul_of_nonneg_left (ih true).2.1 p0)
      (mul_le_mul_of_nonneg_left (ih false).2.1 (sub_nonneg.mpr p1))
    have avg1 : avg ≤ 1 := avgUpper.trans (exact_bounds (.request a d ha hd next) f range).2
    have deficit : ideal - N*(1/2:ℝ)^t ≤ avg := by
      dsimp only [ideal,avg]; nlinarith [mul_le_mul_of_nonneg_left (ih true).2.2 p0,
        mul_le_mul_of_nonneg_left (ih false).2.2 (sub_nonneg.mpr p1)]
    rw [repr]
    change 0≤(1-bad)*avg ∧ (1-bad)*avg ≤ ideal ∧ ideal-(N+1:ℕ)*(1/2:ℝ)^t ≤ (1-bad)*avg
    push_cast
    exact ⟨mul_nonneg (sub_nonneg.mpr b1) avg0,by nlinarith [mul_nonneg b0 avg0],
      by nlinarith [mul_le_mul_of_nonneg_left avg1 b0]⟩

/-- A polynomial call count enters the retry budget only through its logarithm. -/
theorem confidence_bits {N : ℕ} (tree : CoinPlan A N) (m h : ℕ) (calls : N≤2^m) (f : A→ℝ)
    (range : ∀ x, 0≤f x ∧ f x≤1) : exactMean tree f - (1/2:ℝ)^h ≤ cappedMean tree (m+h) f := by
  have prior := (adaptive_timeout tree (m+h) f range).2.2
  have n' : (N:ℝ)≤(2:ℝ)^m := by exact_mod_cast calls
  have width : (N:ℝ)*(1/2:ℝ)^(m+h) ≤ (1/2:ℝ)^h := calc
    _ ≤ (2:ℝ)^m*(1/2:ℝ)^(m+h) := mul_le_mul_of_nonneg_right n' (by positivity)
    _ = _ := by rw [pow_add,← mul_assoc,← mul_pow]; norm_num
  linarith

end CoinPlan
end MatchingPTAS.Resources
