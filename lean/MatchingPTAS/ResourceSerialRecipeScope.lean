import MatchingPTAS.ResourceSerialScheduleStage
import MatchingPTAS.ResourceSerialOnlineChild
import MatchingPTAS.CausalProgramExecution

/-! One static instruction certificate suffices for every reached prefix
of at most n² original records. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall UnknownLength
variable {O I W n cap w v : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

theorem RegisterMachine.recipe_commands (m : RegisterMachine a n cap w v) (A : ℕ)
    (stages : ∀j,(a.spec j).stages≤m.S) (clock : m.clockWidth=wordBits (m.S+3))
    (permitted : ∀z∈a.schedule,Permitted (a.code (cap:=cap) m.units) (val m.one) A m.S z.1) :
      ∀z∈a.schedule,m.Command A (.boundary z.1):=by
  intro z hz
  refine ⟨permitted _ hz,?_⟩
  have bound:=stage_in_schedule I (priceSlots W τ) (fun j=>(a.spec j).stages) (fun j=>(a.spec j).initial)
    (fun j=>(a.spec j).inverseRate) m.S stages z hz
  rw [clock]
  exact (by omega : stageId z.1+1<m.S+3).trans_le (wordBounds (m.S+3) (by omega)).1

theorem RegisterMachine.simple_limits (m : RegisterMachine a n cap w v) (A : ℕ)
    (room : n^2*A+A<2^w) (guard : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ n^2*A<2^m.guardWidth ∧ m.S<2^m.guardWidth)
    (xs : List (Record n)) (next : xs.length<n^2) :
    (xs.length+2)*A<2^w ∧ val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧
       (xs.length+1)*A<2^m.guardWidth ∧ m.S<2^m.guardWidth:=by
  have small:=Nat.mul_le_mul_right A (show xs.length+1≤n^2 from next)
  exact ⟨(by rw [show xs.length+2=(xs.length+1)+1 by omega,Nat.add_mul,one_mul];omega),
    guard.1,guard.2.1,small.trans_lt guard.2.2.1,guard.2.2.2⟩

end MatchingPTAS.Resources.Serial
