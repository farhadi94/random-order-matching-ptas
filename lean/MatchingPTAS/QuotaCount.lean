import MatchingPTAS.ResourceBinomial
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The exact counter used for a stream window has the law of the number
of independently marked physical records, including zero and full windows. -/
namespace MatchingPTAS.Resources
open Finset
variable {α : Type*} [DecidableEq α]

def markMass (p : ℝ) (S U : Finset α) := p^U.card*(1-p)^(S.card-U.card)

theorem count_marked (p : ℝ) (S : Finset α) (k : ℕ) (stat : ℕ → ℝ) :
    binomialMean p S.card k stat = ∑ U∈S.powerset,markMass p S U*stat (k+U.card) := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty => simp [binomialMean,markMass]
  | @insert e S hno ih =>
    rw [card_insert_of_notMem hno, binomialMean, ih, ih, sum_powerset_insert hno, mul_sum,mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro U hu
    have sub := mem_powerset.mp hu
    have ne : e∉U := fun he => hno (sub he)
    have deg := Finset.card_le_card sub
    have shift : S.card+1-U.card = S.card-U.card+1 := by omega
    simp only [markMass,card_insert_of_notMem hno,card_insert_of_notMem ne,shift,Nat.add_sub_add_right,pow_succ]
    rw [show k+1+U.card=k+(U.card+1) by omega]
    ring

theorem quota_atom (p : ℝ) (S : Finset α) (N : ℕ) :
    binomialMean p S.card 0 (fun i => if i=N then 1 else 0) =
      (S.card.choose N : ℝ)*p^N*(1-p)^(S.card-N) := by
  classical
  rw [count_marked]
  simp only [zero_add,mul_ite,mul_one,mul_zero,← Finset.sum_filter,← Finset.powersetCard_eq_filter]
  calc
    _ = ∑ _∈S.powersetCard N, p^N*(1-p)^(S.card-N) := Finset.sum_congr rfl
      (fun U hU => by simp [markMass,(Finset.mem_powersetCard.mp hU).2])
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

end MatchingPTAS.Resources
