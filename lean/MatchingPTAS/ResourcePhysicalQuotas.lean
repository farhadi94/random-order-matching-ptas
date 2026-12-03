import MatchingPTAS.ResourceActualQuotas
import MatchingPTAS.QuotaPermutation

/-! # The PMF used by the physical runner is the paper's binomial split -/
namespace MatchingPTAS.Resources
open Finset PrefixOrders

private theorem decompose (p : ℝ) (N rem start : ℕ) (f : ℕ→ℝ) (bound : start+rem≤N) :
    binomialMean p rem start f = ∑i : Fin (N+1),f i.val *
      binomialMean p rem start (fun j=>if j=i.val then 1 else 0) := by
  induction rem generalizing start with
  | zero=>
    let i : Fin (N+1) := ⟨start,by omega⟩
    simp only [binomialMean]
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro j _ ne
      have no : start≠j.val := fun h=>ne (Fin.ext h.symm)
      simp [no]
    · simp
  | succ rem ih=>
    rw [binomialMean,ih start (by omega),ih (start+1) (by omega)]
    simp only [binomialMean,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring

set_option linter.deprecated false in
theorem quota_draw_atom (p : ℚ) (hp : 0≤p) (hp' : p≤1) (N : ℕ) (i : Fin (N+1)) :
    ((quotaDraw p N) i).toReal = binomialMean (p:ℝ) N 0 (fun j=>if j=i.val then 1 else 0) := by
  let q : NNReal := ⟨(clippedChance p:ℝ),by exact_mod_cast le_min (by norm_num : (0:ℚ)≤1) (le_max_left 0 p)⟩
  have q1 : q≤1 := by apply NNReal.coe_le_coe.mp;change (clippedChance p:ℝ)≤1;exact_mod_cast min_le_left (1:ℚ) (max 0 p)
  have qp : (q:ℝ)=p := by change ((clippedChance p : ℚ):ℝ)=(p:ℝ);rw [clippedChance,max_eq_right hp,min_eq_right hp']
  have h := PMF.binomial_apply_of_le (Nat.le_of_lt_succ i.isLt) q1
  have index : Fin.ofNat (N+1) i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have mass := congrArg ENNReal.toReal h
  have hn : 0≤1-(q:ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr q1)
  rw [index,ENNReal.toReal_ofReal (by positivity)] at mass
  have atom := quota_atom (p:ℝ) (Finset.univ : Finset (Fin N)) i.val
  simp only [Finset.card_univ,Fintype.card_fin] at atom
  rw [atom]
  change ((PMF.binomial q q1 N) i).toReal=_
  simpa only [qp] using mass.symm

theorem quota_draw_mean (p : ℚ) (hp : 0≤p) (hp' : p≤1) (N : ℕ) (f : ℕ→ℝ) :
    (∑i : Fin (N+1),((quotaDraw p N) i).toReal*f i.val) = binomialMean (p:ℝ) N 0 f := by
  rw [decompose (p:ℝ) N N 0 f (by omega)]
  apply Finset.sum_congr rfl;intro i _
  rw [quota_draw_atom p hp hp'];ring

/-- Includes both ordered halves, not just the number of selected labels. -/
theorem implemented_split_atom {A : Type*} [DecidableEq A] (S : Finset A) (p : ℚ) (hp : 0≤p) (hp' : p≤1) (x y : List A) :
    (∑i : Fin (S.card+1),((quotaDraw p S.card) i).toReal *
      orderMean S (fun s=> if s.take i.val=x ∧ s.drop i.val=y then 1 else 0)) =
    if x++y∈orders S then ((p:ℝ)^x.length*(1-(p:ℝ))^y.length) /
      ((x.length.factorial:ℝ)*y.length.factorial) else 0 := by
  exact (quota_draw_mean p hp hp' S.card _).trans (quota_split_atom S (p:ℝ) x y)

end MatchingPTAS.Resources
