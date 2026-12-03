import MatchingPTAS.WeightAttributeBounds
import MatchingPTAS.WeightRouterOriginalExecution
import MatchingPTAS.WeightBilledBudget

/-! Adding original labels preserves the polynomial time and linear
space in the vertex count. This includes both old and new label tables
during an update and the registers normalizing the incoming rational. -/
namespace MatchingPTAS.WeightBlocks
open Resources UnknownLength

theorem original_path_bounds {b : ℕ} (hb : 1<b) (Z d : ℕ) (store fee : Polynomial ℕ) :
    ∃space time : Polynomial ℕ,∀n h B m len,0<n→len≤n*n→
      let Λ:=logBudget n h
      let S:=n*store.eval Λ
      let W:=fee.eval (n+Λ+1)
      m≤Z*n*Λ^d →
      originalResident b B n S Λ m+(13*B+5+2*Λ)+originalPeak b B n S S Λ m≤
        n*(B+Λ)*space.eval Λ ∧
      len*(inputWork B Λ+originalArrival b B n W Λ m)≤time.eval (n+B+Λ+1) := by
  obtain ⟨baseline,routing,outer⟩:=outer_budget_bounds hb store fee
  obtain ⟨traffic,scans⟩:=attribute_time_bound Z d
  let extra : Polynomial ℕ:=96*(Polynomial.C Z*Polynomial.X^d+1)
  refine ⟨baseline+extra,routing+traffic,?_⟩
  intro n h B m len hn length Λ S W bound
  obtain ⟨memory,steps⟩:=outer n h B len hn length
  let U:=Z*Λ^d
  have rows : m≤n*U:=by simpa only [U,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound
  have more:=attribute_space_bound n B Λ U m hn (Nat.succ_pos _) rows
  have size : extra.eval Λ=96*(U+1):=by simp [extra,U]
  have scan:=scans n B h m bound
  have lengthSq : len≤n^2:=by simpa [pow_two] using length
  have charged:= (Nat.mul_le_mul_right (attributeWork Λ m+attributeTraffic Λ B m+inputWork B Λ) lengthSq).trans scan
  constructor
  · rw [Polynomial.eval_add,Nat.mul_add,size]
    change outerResident b B n S+attributeStored Λ B m+(13*B+5+2*Λ)+(outerPeak b B n S S+attributeSpace Λ B m)≤_
    change outerResident b B n S+outerPeak b B n S S≤n*(B+Λ)*baseline.eval Λ at memory
    nlinarith only [memory,more]
  · rw [Polynomial.eval_add]
    change len*outerArrival b B n W≤routing.eval (n+B+Λ+1) at steps
    change len*(inputWork B Λ+(outerArrival b B n W+attributeWork Λ m+attributeTraffic Λ B m))≤_
    nlinarith only [steps,charged]

end MatchingPTAS.WeightBlocks
