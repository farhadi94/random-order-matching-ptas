import MatchingPTAS.ResourceSerialOperation
import MatchingPTAS.CausalCommandPlan
import MatchingPTAS.ResourceCommandGuard
/-! Public width of the stage register for every real command. -/
namespace MatchingPTAS.Resources.Serial
variable {k : ℕ}

theorem group_stage (g : Fin k) (S : ℕ) (p : ℚ) (t : ℕ→ℕ) (z) (mem : z∈groupPlan g S p t) :
    stageId z.1≤S:=by
  simp only [groupPlan,List.mem_append,List.mem_singleton,List.mem_flatMap] at mem
  rcases mem with ((rfl| ⟨i,hi,within⟩)|rfl)
  · exact Nat.zero_le _
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at within
    rcases within with rfl|rfl|rfl|rfl <;> exact (List.mem_range.mp hi).le
  · rfl

theorem stage_in_schedule (I D : ℕ) (st : Fin k→ℕ) (p : Fin k→ℚ) (t : Fin k→ℕ→ℕ)
    (S : ℕ) (stages : ∀j,st j≤S) (z) (mem : z∈CausalCommandPlan.program I D st p t) :
    stageId z.1≤S:=by
  have somewhere:=(CausalCommandPlan.program_sublist I D st p t).subset mem
  obtain ⟨g,_,src⟩:=List.mem_flatMap.mp somewhere
  exact (group_stage g (st g) (p g) (t g) z src).trans (stages g)

theorem schedule_stage (I D : ℕ) (st : Fin k→ℕ) (p : Fin k→ℚ) (t : Fin k→ℕ→ℕ)
    (S : ℕ) (stages : ∀j,st j≤S) (z) (mem : z∈CausalCommandPlan.program I D st p t) :
    stageId z.1+1<2^wordBits (S+2) :=by
  have somewhere:=(CausalCommandPlan.program_sublist I D st p t).subset mem
  obtain ⟨g,_,src⟩:=List.mem_flatMap.mp somewhere
  have bound:=(group_stage g (st g) (p g) (t g) z src).trans (stages g)
  exact (by omega : stageId z.1+1<S+2).trans_le (wordBounds (S+2) (by omega)).1

end MatchingPTAS.Resources.Serial
