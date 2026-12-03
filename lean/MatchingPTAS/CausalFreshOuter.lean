import MatchingPTAS.CausalOuterColorSchedule
import MatchingPTAS.CausalGroupDigits

/-! The archive and unread edges at an outer marker can be exposed before
drawing its cut and seed. The continuation sees the complete coloring,
the restored journal and the same immutable edge tickets. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
variable {n k cap b m O I W : ℕ} {τ : ℚ} {T : Type}

def initialHistory (χ : Vector (Finset (Fin n)) b) : FullHistory n k cap b :=
  ⟨χ,some (emptyFrame χ),[]⟩

theorem initial_shape (χ : Vector (Finset (Fin n)) b) : shapeGuard (emptyFrame (k:=k) (cap:=cap) χ)=true := by
  simp [shapeGuard,emptyFrame,scratchAlive,isStopped]

theorem initial_law (colors : PMF (Vector (Finset (Fin n)) b)) :
    tracedStart colors (shapeGuard (k:=k) (cap:=cap))=colors.map initialHistory := by
  unfold tracedStart
  simp only [initial_shape,if_true]
  rfl

theorem draw_count {α : Type} (L : List (PMF α)) (xs : List α) (seen : xs∈(draws L).support) :
    xs.length=L.length := by
  induction L generalizing xs with
  | nil=>simp [draws] at seen;subst xs;rfl
  | cons p ps ih=>
    obtain ⟨_,_,h⟩:=(PMF.mem_support_bind_iff _ _ _).mp seen
    obtain ⟨ys,hy,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp h
    simp [ih ys hy]

theorem ProgramRecipe.reveal_after_marker (a : ProgramRecipe O I W τ) (o : Fin O)
    (D : ℕ) (id : Edge n ↪ Fin m) (tab : Fin m→EdgeTicket a.K D)
    (unit : Record n→ℕ) (U : Finset (Record n)) (old : List (ColorBlock n)) (count : old.length=o.val)
    (future : PMF (List (ColorBlock n))) (finish : List (ColorBlock n)→Position n a.K cap a.B→PMF T) :
    let pack:=packColorRows a.seedTime (n:=n)
    let past:=physicalRequests (a.code unit) shapeGuard D id tab (a.throughMarker o)
    let update:=fun χ (y : Position n a.K cap a.B)=>(historyColors χ y.1,y.2)
    future.bind (fun more=> (past (initialHistory (pack (old++more)),U)).bind (finish (old++more)))=
      (past (initialHistory (pack old),U)).bind (fun y=>future.bind fun more=>
        finish (old++more) (update (pack (old++more)) y)) := by
  intro pack past update
  have move (more : List (ColorBlock n)) :
      (past (initialHistory (pack old),U)).map (update (pack (old++more)))=
        past (initialHistory (pack (old++more)),U) := by
    have before : fixedColor (pack old) (initialHistory (k:=a.K) (cap:=cap) (pack old)) := by
      intro s hs;cases hs;rfl
    have blanked : blank (o.val*(I+1)*priceSlots W τ) (initialHistory (k:=a.K) (cap:=cap) (pack old)) := by
      intro s hs j _;cases hs;simp [emptyFrame]
    exact a.color_boundary o _ (a.through_marker o).1 D id tab old more count unit U _ before blanked
  simp_rw [←move,PMF.bind_map]
  exact PMF.bind_comm _ _ _

theorem ProgramRecipe.outer_reveal_law (a : ProgramRecipe O I W τ) (o : Fin O)
    (D : ℕ) (id : Edge n ↪ Fin m) (tab : Fin m→EdgeTicket a.K D)
    (unit : Record n→ℕ) (U : Finset (Record n))
    (finish : Position n a.K cap a.B→PMF T) :
    let pack:=packColorRows a.seedTime (n:=n)
    let past:=physicalRequests (a.code unit) shapeGuard D id tab (a.throughMarker o)
    let schedules:=(List.finRange O).map a.seedTime
    let prior:=draws ((schedules.take o.val).map (outerLottery n))
    let later:=draws ((schedules.drop (o.val+1)).map (outerLottery n))
    (tracedStart (physicalColors n a.seedTime) shapeGuard).bind (fun h=>(past (h,U)).bind finish)=
      prior.bind (fun old=>(past (initialHistory (pack old),U)).bind (fun y=>
        (outerLottery n (a.seedTime o)).bind (fun z=>later.bind (fun tail=>
          finish (historyColors (pack (old++z::tail)) y.1,y.2))))) := by
  intro pack past schedules prior later
  have size : schedules.length=O:=by simp [schedules]
  have valid : o.val<schedules.length:=lt_of_lt_of_eq o.isLt size.symm
  have split : schedules=schedules.take o.val++a.seedTime o::schedules.drop (o.val+1) := by
    have own : schedules[o.val]=a.seedTime o:=by simp [schedules]
    rw [←own,List.getElem_cons_drop valid,List.take_append_drop]
  let future:=(outerLottery n (a.seedTime o)).bind (fun z=>later.map (fun tail=>z::tail))
  rw [initial_law,physicalColors,PMF.bind_map,PMF.bind_map]
  change (draws (schedules.map (outerLottery n))).bind _=_
  rw [show draws (schedules.map (outerLottery n))=prior.bind (fun old=>future.map (fun more=>old++more)) by
    conv_lhs => rw [split,draw_color_block]
    simp only [future,PMF.map_bind,PMF.map_comp,Function.comp_def];rfl]
  rw [PMF.bind_bind,←PMF.bindOnSupport_eq_bind,←PMF.bindOnSupport_eq_bind]
  congr 1;funext old ho
  have length:=draw_count _ old ho
  have count : old.length=o.val:=by simpa [prior,size,Nat.min_eq_left (Nat.le_of_lt o.isLt)] using length
  rw [PMF.bind_map]
  have eq:=a.reveal_after_marker o D id tab unit U old count future (fun _=>finish)
  simpa only [past,pack,future,PMF.bind_bind,PMF.bind_map,Function.comp_def] using eq

end MatchingPTAS.CausalCall
