import MatchingPTAS.CausalColorBoundary

/-! The actual scheduler can be split immediately after the outer marker.
At this split, every past callback read a strictly earlier outer color row. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources CausalCommandPlan
variable {O I W : ℕ} {τ : ℚ}

def ProgramRecipe.throughMarker (a : ProgramRecipe O I W τ) (o : Fin O) :=
  let first:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
  ((List.finRange a.K).take (first.val+1)).flatMap (commandGroup I (priceSlots W τ) (fun j=>(a.spec j).stages)
      (fun j=>(a.spec j).initial) (fun j=>(a.spec j).inverseRate))

theorem ProgramRecipe.through_marker (a : ProgramRecipe O I W τ) (o : Fin O) :
    a.colorsBefore o (a.throughMarker o) ∧ ∃tail,a.schedule=a.throughMarker o++tail := by
  let d:=priceSlots W τ
  let group:=commandGroup I d (fun j=>(a.spec j).stages) (fun j=>(a.spec j).initial) (fun j=>(a.spec j).inverseRate)
  let first:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
  have offset : first.val=o.val*(I+1)*d:=by simp [first,ProgramRecipe.first,groupID,slotID,epoch,d]
  refine ⟨?_,((List.finRange a.K).drop (first.val+1)).flatMap group,?_⟩
  · intro w hw
    obtain ⟨z,whereZ,rfl⟩:=List.mem_map.mp hw
    obtain ⟨j,whereJ,mem⟩:=List.mem_flatMap.mp whereZ
    obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp whereJ
    have idx:=congrArg Fin.val eq
    simp only [List.getElem_take,List.getElem_finRange,Fin.val_cast] at idx
    have before : i<first.val+1:=by
      have sz: i<min (first.val+1) a.K:=by simpa only [List.length_take,List.length_finRange] using hi
      exact lt_of_lt_of_le sz (min_le_left _ _)
    have h : z.1∈(group j).map Prod.fst:=List.mem_map.mpr ⟨z,mem,rfl⟩
    by_cases early : j.val<first.val
    · exact Or.inl ((command_owner I _ _ _ _ j z.1 h) ▸ offset ▸ early)
    · have same : j=first:=Fin.ext (by omega)
      rw [same,group_projection] at h
      have mark:=scheduled_outer (D:=d) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) o (fun j=>(a.spec j).stages)
      change z.1∈groupWindows I d _ first at h
      change groupWindows I d (fun j=>(a.spec j).stages) first=[.mark first] at mark
      rw [mark] at h
      exact Or.inr (List.mem_singleton.mp h)
  · change (List.finRange a.K).flatMap group=((List.finRange a.K).take (first.val+1)).flatMap group++((List.finRange a.K).drop (first.val+1)).flatMap group
    rw [←List.flatMap_append,List.take_append_drop]

end MatchingPTAS.CausalCall
