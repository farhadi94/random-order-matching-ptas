import MatchingPTAS.CausalPriceSchedule
import MatchingPTAS.CausalOuterMarkLaw

/-! The marking request for each group occurs exactly once. Every
subsequent request preserves all strictly earlier frozen slots. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources CausalCommandPlan
variable {O I W : ℕ} {τ : ℚ}

theorem stages_unmarked {k : ℕ} (g : Fin k) (d : ℕ→ℕ) (N i : ℕ) :
    .mark g∉(groupStages g d N i).map Prod.fst := by
  rw [original_stage_list]
  intro seen
  obtain ⟨u,hu,eq⟩:=List.mem_map.mp seen
  obtain ⟨j,_,step⟩:=List.mem_flatMap.mp hu
  rcases List.mem_append.mp step with sample|close
  · simp [stageRequests] at sample
    rcases sample with rfl|rfl|rfl <;> contradiction
  · simp at close;subst u;contradiction

theorem ProgramRecipe.mark_isolated (a : ProgramRecipe O I W τ) (g : Fin a.K) :
    .mark g∉(a.initialPart g).map Prod.fst ∧ .mark g∉(a.finalPart g).map Prod.fst := by
  exact ⟨fun h=>lt_irrefl _ (a.earlier_owner g _ h),fun h=>lt_irrefl _ (a.later_owner g _ h)⟩

theorem ProgramRecipe.outer_marker_schedule (a : ProgramRecipe O I W τ) (o : Fin O) :
    let g:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
    a.schedule=(a.initialPart g++[(.mark g,.random (a.spec g).initial)])++a.finalPart g := by
  intro g
  have eq : a.schedule=a.throughMarker o++a.finalPart g:=by
    unfold ProgramRecipe.schedule throughMarker finalPart
    rw [←List.flatMap_append,List.take_append_drop]
    rfl
  rw [eq,a.outer_commands o]
  rfl

def ProgramRecipe.afterInnerMark (a : ProgramRecipe O I W τ) (g : Fin a.K) :=
  let h:=a.spec g
  (groupStages g h.inverseRate h.stages 0++[(.freeze g h.stages,.boundary)])++a.finalPart g

theorem ProgramRecipe.inner_marker_schedule (a : ProgramRecipe O I W τ) (o : Fin O) (i : Fin I) :
    let g:=ProgramRecipe.first (W:=W) (τ:=τ) o i.succ
    a.schedule=(a.initialPart g++[(.mark g,.random (a.spec g).initial)])++a.afterInnerMark g ∧
      .mark g∉(a.afterInnerMark g).map Prod.fst := by
  intro g
  constructor
  · rw [a.inner_commands o i]
    simp only [afterInnerMark,trainRequests,List.append_assoc,g]
  · simp only [afterInnerMark,List.map_append,List.mem_append,List.map_singleton,
      List.mem_singleton]
    simp [stages_unmarked,(a.mark_isolated g).2]

theorem ProgramRecipe.future_keeps_previous {n cap : ℕ} (a : ProgramRecipe O I W τ) (unit : Record n→ℕ)
    (g : Fin a.K) (w : Window a.K) (later : g.val≤(groupOfWindow w).val) :
    ∀j : Fin a.K,j.val<g.val→freezer w≠some ((a.code (cap:=cap) unit).group j) := by
  intro j earlier eq
  have same : groupOfWindow w=(a.code (cap:=cap) unit).group j:=by cases w <;> simp_all [freezer,groupOfWindow]
  have below : ((a.code (cap:=cap) unit).group j).val≤j.val:=Nat.div_mul_le_self _ _
  rw [same] at later
  omega

end MatchingPTAS.CausalCall
