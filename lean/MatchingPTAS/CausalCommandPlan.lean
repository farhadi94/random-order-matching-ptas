import MatchingPTAS.CausalCallSchedule
import MatchingPTAS.ResourceActualQuotas

/-! The physical command list for the outer and inner rounds. An outer
boundary only marks its archive. Each inner group marks, trains and freezes
all of its price tests together. -/
namespace MatchingPTAS.CausalCommandPlan
open Resources CausalCall
variable {k : ℕ}

def commandGroup (I D : ℕ) (st : Fin k→ℕ) (p : Fin k→ℚ) (t : Fin k→ℕ→ℕ) (g : Fin k) :
    List (Window k×Request) :=
  if g.val%D≠0 then [] else if (g.val/D)%(I+1)=0 then [(.mark g,.random (p g))]
  else groupPlan g (st g) (p g) (t g)

def program (I D : ℕ) (st : Fin k→ℕ) (p : Fin k→ℚ) (t : Fin k→ℕ→ℕ) :=
  (List.finRange k).flatMap (commandGroup I D st p t)

theorem group_projection (I D : ℕ) (st : Fin k→ℕ) (p : Fin k→ℚ) (t : Fin k→ℕ→ℕ) (g : Fin k) :
    (commandGroup I D st p t g).map Prod.fst=groupWindows I D st g := by
  unfold commandGroup groupWindows
  split
  · rfl
  · split
    · rfl
    · simp [groupPlan,trainingWindows,List.map_flatMap,Function.comp_def]

theorem program_projection (I D : ℕ) (st : Fin k→ℕ) (p : Fin k→ℚ) (t : Fin k→ℕ→ℕ) :
    (program I D st p t).map Prod.fst=windows I D st := by
  simp only [program,windows,List.map_flatMap,group_projection]

theorem program_sublist (I D : ℕ) (st : Fin k→ℕ) (p : Fin k→ℚ) (t : Fin k→ℕ→ℕ) :
    (program I D st p t).Sublist ((List.finRange k).flatMap (fun g => groupPlan g (st g) (p g) (t g))) := by
  have sub (g : Fin k) : (commandGroup I D st p t g).Sublist (groupPlan g (st g) (p g) (t g)) := by
    unfold commandGroup;split
    · exact List.nil_sublist _
    · split
      · apply List.singleton_sublist.mpr;simp [groupPlan]
      · exact List.Sublist.refl _
  unfold program
  induction (List.finRange k) with
  | nil => rfl
  | cons g tail ih =>
    simp only [List.flatMap_cons];exact (sub g).append ih

end MatchingPTAS.CausalCommandPlan
