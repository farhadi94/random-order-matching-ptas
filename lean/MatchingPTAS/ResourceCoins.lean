import MatchingPTAS.SamplingConcentration
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Nat.Log

/-! # Bounded-time exact rational coins from independent uniform binary words

A rejected word is retried. Exhausting the fixed retry budget is reported as
a failure, so it cannot silently bias the successful answers. -/
noncomputable section
namespace MatchingPTAS.Resources
open Concentration

/-- A length-t tape contains t fresh k-bit words when U=2^k. -/
def draw (a d U : ℕ) : (t : ℕ) → (Fin t → Fin U) → Option Bool
  | 0, _ => none
  | t+1, z => if (z 0).val < d then some (decide ((z 0).val < a))
    else draw a d U t (fun i => z i.succ)

private theorem below_card (U k : ℕ) (hk : k≤U) :
    (Finset.univ.filter (fun i : Fin U => i.val < k)).card = k := by
  let e : {i : Fin U // i.val < k} ≃ Fin k :=
    { toFun := fun i => ⟨i.1,i.2⟩
      invFun := fun i => ⟨⟨i.val,lt_of_lt_of_le i.isLt hk⟩,i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

private theorem uniform_cut (U k : ℕ) [NeZero U] (hk : k≤U) (x y : ℝ) :
    oneMean (PMF.uniformOfFintype (Fin U)) (fun i => if i.val < k then x else y) =
    ((k:ℝ)*x + ((U:ℝ)-k)*y)/U := by
  classical
  have pos : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have uniform (i : Fin U) : ((PMF.uniformOfFintype (Fin U)) i).toReal = (U:ℝ)⁻¹ := by
    simp [PMF.uniformOfFintype_apply]
  have hi := below_card U k hk
  have hc : (Finset.univ.filter (fun i : Fin U => ¬i.val<k)).card = U-k := by
    rw [Finset.filter_not,Finset.card_sdiff_of_subset (Finset.filter_subset ..),hi]; simp
  unfold oneMean
  simp_rw [uniform]; rw [← Finset.mul_sum,Finset.sum_ite]
  simp only [Finset.sum_const, hi,hc,nsmul_eq_mul,Nat.cast_sub hk]; ring

private theorem constant_word (U : ℕ) [NeZero U] (t : ℕ) (x : ℝ) :
    productMean (fun _ : Fin t => PMF.uniformOfFintype (Fin U)) (fun _ => x) = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change oneMean _ (fun _ => productMean _ (fun _ => x)) = _
    simp only [ih]
    have h := uniform_cut U U le_rfl x x
    simpa [Nat.cast_ne_zero.mpr (NeZero.ne U)] using h

/-- The law of the concrete retry loop tested against any real-valued payoff.
One exact a/d coin is mixed with the explicit abort atom. -/
theorem draw_law (a d U : ℕ) [NeZero U] (ha : a≤d) (hd : d≤U) (positive : 0<d)
    (t : ℕ) (f : Option Bool → ℝ) :
    let q := ((U:ℝ)-d)/U
    let ideal := ((a:ℝ)*f (some true) + ((d:ℝ)-a)*f (some false))/d
    productMean (fun _ : Fin t => PMF.uniformOfFintype (Fin U)) (fun z => f (draw a d U t z)) =
      (1-q^t)*ideal + q^t*f none := by
  let μ := PMF.uniformOfFintype (Fin U)
  let q := ((U:ℝ)-d)/U
  let ideal := ((a:ℝ)*f (some true) + ((d:ℝ)-a)*f (some false))/d
  induction t with
  | zero => simp [productMean,draw]
  | succ t ih =>
    let rest := (1-q^t)*ideal + q^t*f none
    have val (x : Fin U) :
        productMean (fun _ : Fin t => μ) (fun z => f (draw a d U (t+1) (Fin.cons x z))) =
          if x.val < a then f (some true) else if x.val < d then f (some false) else rest := by
      by_cases lo : x.val<a
      · have good := lt_of_lt_of_le lo ha
        simp [draw,Fin.cons_zero,lo,good,μ,constant_word]
      · by_cases good : x.val<d
        · simp [draw,Fin.cons_zero,lo,good,μ,constant_word]
        · simpa [draw,Fin.cons_zero,Fin.cons_succ,lo,good,rest,q,ideal,μ] using ih
    change oneMean μ (fun x => productMean _ (fun z => f (draw a d U (t+1) (Fin.cons x z)))) = _
    rw [congrArg (oneMean μ) (funext val)]
    let base (i : Fin U) : ℝ := if i.val<d then f (some false) else rest
    let bonus (i : Fin U) : ℝ := if i.val<a then f (some true)-f (some false) else 0
    have split (i : Fin U) : (if i.val<a then f (some true) else if i.val<d then f (some false) else rest)
          = base i + bonus i := by
      by_cases h : i.val<a
      · simp [h,base,bonus,lt_of_lt_of_le h ha]
      · simp [h,base,bonus]
    have add (g h : Fin U → ℝ) : oneMean μ (fun i => g i+h i) = oneMean μ g + oneMean μ h := by
      simp [oneMean,mul_add,Finset.sum_add_distrib]
    simp_rw [split]; rw [add,show oneMean μ base = _ from uniform_cut U d hd _ _,
      show oneMean μ bonus = _ from uniform_cut U a (ha.trans hd) _ _]
    dsimp only [rest,q,ideal]
    rw [pow_succ]
    have hn : (U:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne U)
    have hd' : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr positive.ne'
    field_simp; ring

/-- Choose the least power of two at least d, using log₂(d−1)+1 for d>1. -/
def wordBits (d : ℕ) : ℕ := if d≤1 then 0 else Nat.log 2 (d-1)+1

theorem wordBounds (d : ℕ) (hd : 0<d) : d ≤ 2^(wordBits d) ∧ 2^(wordBits d) ≤ 2*d := by
  by_cases h : d≤1
  · have : d=1 := by omega
    subst d; norm_num [wordBits]
  · simp only [wordBits,h,if_false]
    have lower := Nat.lt_pow_succ_log_self (b:=2) (by decide) (d-1)
    have upper := Nat.pow_log_le_self 2 (by omega : d-1 ≠ 0)
    rw [pow_succ]
    constructor <;> omega

/-- In particular a fixed timeout t costs at most 2^{-t} in failure probability. -/
theorem timeout_probability (a d : ℕ) (ha : a≤d) (hd : 0<d) (t : ℕ) :
    let U := 2^(wordBits d)
    productMean (fun _ : Fin t => PMF.uniformOfFintype (Fin U)) (fun z =>
       if draw a d U t z = none then 1 else 0) ≤ (1/2:ℝ)^t := by
  let U := 2^(wordBits d)
  have hu : 0 < U := pow_pos (by decide) _
  let : NeZero U := ⟨hu.ne'⟩
  have ⟨low,upper⟩ := wordBounds d hd
  have law := draw_law a d U ha low hd t (fun x => if x = none then 1 else 0)
  simp only [reduceCtorEq,if_false,mul_zero,add_zero,zero_div,mul_zero,if_true,mul_one,zero_add] at law
  change _ ≤ (1/2:ℝ)^t
  rw [law]
  have hU : (0:ℝ)<U := Nat.cast_pos.mpr hu
  apply pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (by exact_mod_cast low)) hU.le)
  apply (div_le_iff₀ hU).mpr
  have h : (U:ℝ) ≤ 2*d := by exact_mod_cast upper
  linarith

end MatchingPTAS.Resources
