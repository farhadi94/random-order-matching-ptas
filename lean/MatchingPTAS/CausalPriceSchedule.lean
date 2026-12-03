import MatchingPTAS.CausalMasterRisk
import MatchingPTAS.CausalColorOrder

/-! The fixed known-length schedule splits at every numbered price test
into the old groups, its own marked training and freeze, then only later
groups. No ownership premise is left to the individual test. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources CausalCommandPlan
open scoped Classical
variable {O I W n cap : ℕ} {τ : ℚ}

def ProgramRecipe.initialPart (a : ProgramRecipe O I W τ) (g : Fin a.K) :=
  ((List.finRange a.K).take g.val).flatMap (commandGroup I (priceSlots W τ)
    (fun j=>(a.spec j).stages) (fun j=>(a.spec j).initial) (fun j=>(a.spec j).inverseRate))

def ProgramRecipe.finalPart (a : ProgramRecipe O I W τ) (g : Fin a.K) :=
  ((List.finRange a.K).drop (g.val+1)).flatMap (commandGroup I (priceSlots W τ)
    (fun j=>(a.spec j).stages) (fun j=>(a.spec j).initial) (fun j=>(a.spec j).inverseRate))

theorem original_stage_list {k : ℕ} (g : Fin k) (t : ℕ→ℕ) (N i : ℕ) :
    groupStages g t N i=(List.range' i N).flatMap (fun j=>stageRequests g j (t j)++[(.close g j,.boundary)]) := by
  induction N generalizing i with
  | zero=>rfl
  | succ N ih=>simp only [groupStages,List.range'_succ,List.flatMap_cons,Nat.add_one,ih]

theorem ProgramRecipe.inner_commands (a : ProgramRecipe O I W τ) (o : Fin O) (i : Fin I) :
    let g:=first (W:=W) (τ:=τ) o i.succ
    let h:=a.spec g
    a.schedule=a.initialPart g++((trainRequests g h.initial h.inverseRate h.stages++[(.freeze g h.stages,.boundary)])++a.finalPart g) := by
  intro g h
  let d:=priceSlots W τ
  have pos : 0<d:=Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have valid : g.val<(List.finRange a.K).length:=by simp
  have split : List.finRange a.K=((List.finRange a.K).take g.val)++g::(List.finRange a.K).drop (g.val+1):=by
    rw [←List.singleton_append,←List.append_assoc]
    have take : (List.finRange a.K).take g.val++[g]=(List.finRange a.K).take (g.val+1):=by
      rw [List.take_succ_eq_append_getElem valid];simp
    rw [take,List.take_append_drop]
  let grp:=commandGroup I d (fun j=>(a.spec j).stages) (fun j=>(a.spec j).initial) (fun j=>(a.spec j).inverseRate)
  have residue : epoch o i.succ%(I+1)=i.val+1:=by rw [epoch,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt i.succ.isLt];rfl
  have start : g.val=epoch o i.succ*d:=by simp [g,ProgramRecipe.first,groupID,slotID,d]
  have group : grp g=trainRequests g h.initial h.inverseRate h.stages++[(.freeze g h.stages,.boundary)] := by
    simp only [grp,commandGroup,start,Nat.mul_mod_left,Nat.mul_div_left _ pos,residue,Nat.add_one_ne_zero,ne_eq,not_true_eq_false,if_false,h,groupPlan,trainRequests,original_stage_list,List.range_eq_range',stageRequests]
    rfl
  change (List.finRange a.K).flatMap grp=_
  conv_lhs=>rw [split,List.flatMap_append,List.flatMap_cons,group]
  rfl

theorem ProgramRecipe.earlier_owner (a : ProgramRecipe O I W τ) (g : Fin a.K) (w : Window a.K)
    (present : w∈(a.initialPart g).map Prod.fst) : (groupOfWindow w).val<g.val := by
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp present
  obtain ⟨j,whereJ,yes⟩:=List.mem_flatMap.mp hz
  have owner:= command_owner I (priceSlots W τ) _ _ _ j z.1 (List.mem_map.mpr ⟨z,yes,rfl⟩)
  obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp whereJ
  have val:=congrArg Fin.val eq
  simp only [List.getElem_take,List.getElem_finRange,Fin.val_cast] at val
  rw [owner,←val]
  exact lt_of_lt_of_le hi (by simp)

theorem ProgramRecipe.later_owner (a : ProgramRecipe O I W τ) (g : Fin a.K) (w : Window a.K)
    (present : w∈(a.finalPart g).map Prod.fst) : g.val<(groupOfWindow w).val := by
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp present
  obtain ⟨j,whereJ,yes⟩:=List.mem_flatMap.mp hz
  have owner:=command_owner I (priceSlots W τ) _ _ _ j z.1 (List.mem_map.mpr ⟨z,yes,rfl⟩)
  obtain ⟨i,_,eq⟩:=List.mem_iff_getElem.mp whereJ
  have val:=congrArg Fin.val eq
  simp only [List.getElem_drop,List.getElem_finRange,Fin.val_cast] at val
  rw [owner,←val];omega

end MatchingPTAS.CausalCall
