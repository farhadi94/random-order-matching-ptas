import MatchingPTAS.QuotaCount
import MatchingPTAS.PrefixOrders

/-! The actual known-length implementation draws only a binomial count and
consumes that many records of a uniform permutation. This gives the exact
joint probability of every ordered prefix and ordered continuation. -/
noncomputable section
namespace MatchingPTAS.Resources
open Finset PrefixOrders
variable {α : Type*} [DecidableEq α]

theorem order_cut_atom (S : Finset α) (N : ℕ) (hN : N≤S.card) (x y : List α) :
    orderMean S (fun q => if q.take N=x ∧ q.drop N=y then 1 else 0) =
      if N=x.length ∧ x++y∈orders S then 1/(S.card.factorial:ℝ) else 0 := by
  classical
  have same (q : List α) (hq : q∈orders S) : q.take N=x ∧ q.drop N=y ↔ N=x.length ∧ q=x++y := by
    constructor
    · rintro ⟨hx,hy⟩
      have lx := congrArg List.length hx
      simp only [List.length_take,order_length hq,Nat.min_eq_left hN] at lx
      exact ⟨lx,by rw [← hx,← hy,List.take_append_drop]⟩
    · rintro ⟨hn,rfl⟩
      rw [hn]; exact ⟨List.take_left,List.drop_left⟩
  unfold orderMean
  rw [Finset.sum_congr rfl (fun q hq => if_congr (same q hq) rfl rfl)]
  by_cases hk : N=x.length <;> by_cases hxy : x++y∈orders S <;> simp [hk,hxy]

/-- Conditional on the set in the first interval, all prefix and continuation
orders have equal mass. The formula displays the independent marking
probability and the two separate uniform order factors. -/
theorem quota_split_atom (S : Finset α) (p : ℝ) (x y : List α) :
    binomialMean p S.card 0 (fun N => orderMean S
      (fun q => if q.take N=x ∧ q.drop N=y then 1 else 0)) =
      if x++y∈orders S then (p^x.length*(1-p)^y.length) /
        ((x.length.factorial:ℝ)*y.length.factorial) else 0 := by
  classical
  rw [count_marked]
  simp only [Nat.zero_add]
  by_cases good : x++y∈orders S
  · rw [if_pos good]
    have len : x.length+y.length=S.card := by simpa using order_length good
    have xl : x.length≤S.card := by omega
    have yl : S.card-x.length=y.length := by omega
    calc
      _ = (∑ U∈S.powerset,markMass p S U*(if U.card=x.length then (1:ℝ) else 0))/(S.card.factorial:ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro U hU
        rw [order_cut_atom _ U.card (Finset.card_le_card (Finset.mem_powerset.mp hU))]
        by_cases eq : U.card=x.length <;> simp [eq,good,div_eq_mul_inv]
      _ = binomialMean p S.card 0 (fun N => if N=x.length then 1 else 0)/(S.card.factorial:ℝ) := by
        rw [count_marked];simp only [Nat.zero_add]
      _ = _ := by
        rw [quota_atom,yl]
        have dc := Nat.choose_mul_factorial_mul_factorial xl
        rw [yl] at dc
        have fac : (S.card.choose x.length:ℝ)*x.length.factorial*y.length.factorial=S.card.factorial := by exact_mod_cast dc
        rw [div_eq_div_iff (by positivity) (by positivity)]
        calc
          _ = (p^x.length*(1-p)^y.length)*((S.card.choose x.length:ℝ)*x.length.factorial*y.length.factorial) := by ring
          _ = _ := by rw [fac]
  · rw [if_neg good]
    apply Finset.sum_eq_zero
    intro U hU
    simp [order_cut_atom S _ (Finset.card_le_card (Finset.mem_powerset.mp hU)) x y,good]

end MatchingPTAS.Resources
