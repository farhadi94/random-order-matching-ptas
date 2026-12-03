import MatchingPTAS.WeightRetryTransfer

/-! An additive probability loss on each order has the same additive
loss after averaging over uniformly random original edges. -/
noncomputable section
namespace MatchingPTAS
open Finset UnknownLength PrefixOrders
open scoped Classical

private theorem atom_average {n : ℕ} (G : GraphInput n) (p : List (Record n)→PMF Bool) :
    ((G.uniformOrder.bind p) true).toReal=∑xs∈G.orders,(G.uniformOrder xs).toReal*(p xs true).toReal := by
  rw [PMF.bind_apply,tsum_eq_sum (s:=G.orders) (fun xs hx=>show G.uniformOrder xs*p xs true=0 by
    rw [(G.uniformOrder.apply_eq_zero_iff xs).mpr (fun hs=>hx ((G.mem_orders xs).mpr ((G.uniformOrder_support xs).mp hs))),zero_mul])]
  rw [ENNReal.toReal_sum (fun xs _=>ENNReal.mul_ne_top (G.uniformOrder.apply_ne_top xs) ((p xs).apply_ne_top true))]
  simp only [ENNReal.toReal_mul]

theorem success_from_orders {n : ℕ} (G : GraphInput n) (ε slack : ℝ) (A C : OnePass n) :
    let event:=fun M=>decide (G.good ε M)
    (∀xs∈G.orders,((((A.read A.start xs).bind A.finish).map event) true).toReal-slack≤
      ((((C.read C.start xs).bind C.finish).map event) true).toReal) →
    (A.successProbability G ε).toReal-slack≤(C.successProbability G ε).toReal := by
  intro event localBound
  have measure (M : OnePass n) :
      (M.successProbability G ε).toReal=
        ∑xs∈G.orders,(G.uniformOrder xs).toReal*((((M.read M.start xs).bind M.finish).map event) true).toReal := by
    have ev : event ⁻¹' ({true}:Set Bool)={x|G.good ε x}:=by ext x;simp [event]
    rw [OnePass.successProbability,←ev,←PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_apply_singleton,
      OnePass.output,PMF.map_bind,atom_average]
  have total : (∑xs∈G.orders,(G.uniformOrder xs).toReal)=1:=by
    have h:=atom_average G (fun _=>PMF.pure true)
    simpa using h.symm
  rw [measure,measure,←one_mul slack,←total,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply sum_le_sum
  intro xs hxs
  rw [←mul_sub]
  exact mul_le_mul_of_nonneg_left (localBound xs hxs) ENNReal.toReal_nonneg

end MatchingPTAS
