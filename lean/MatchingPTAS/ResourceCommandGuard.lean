import MatchingPTAS.ResourcePhysicalGuardLaw
import MatchingPTAS.CausalCommandPlan

/-! ## Every boundary in the mark-only/full-group schedule is permitted -/
namespace MatchingPTAS.Resources
variable {k : ℕ}

theorem group_permitted (g : Fin k→Geometry) (j : Fin k) (E : ℕ) (size : (g j).stages≤E)
    (p : ℚ) (rate : ℕ→ℕ) : ∀z∈groupPlan j (g j).stages p rate,allowedGeom g E z.1 := by
  intro z hz
  simp only [groupPlan,List.append_assoc,List.mem_append,List.mem_flatMap,List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl|⟨i,inRange,hi⟩|rfl
  · trivial
  · have before:=List.mem_range.mp inRange
    rcases hi with rfl|rfl|rfl|rfl
    · trivial
    · exact before
    · trivial
    · exact before.trans_le size
  · exact size

theorem command_permitted (g : Fin k→Geometry) (I T E : ℕ) (p : Fin k→ℚ) (rate : Fin k→ℕ→ℕ)
    (bounds : ∀j,(g j).stages≤E) :
    ∀z∈CausalCommandPlan.program I T (fun j=>(g j).stages) p rate,allowedGeom g E z.1 := by
  intro z hz
  have h:=(CausalCommandPlan.program_sublist I T (fun j=>(g j).stages) p rate).subset hz
  obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp h
  exact group_permitted g j E (bounds j) (p j) (rate j) z hj

end MatchingPTAS.Resources
