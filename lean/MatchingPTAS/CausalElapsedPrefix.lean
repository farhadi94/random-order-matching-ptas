import MatchingPTAS.CausalPrefixTrace
import MatchingPTAS.CausalProgramExecution

/-! All original edges that have arrived before a scheduled group marker
belong to the global comparison prefix, including when windows are empty. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength
variable {n k cap b O I W : ℕ} {τ : ℚ}

private def ahead (g : Fin k) : Op (Window k) (Record n)→Bool
  | .boundary (.mark j)=>decide (g≠j)
  | _=>true
private def offered : Op (Window k) (Record n)→List (Record n)
  | .arrival _ x=>[x]
  | _=>[]

private theorem offered_before (g : Fin k) (p : List (Window k×ℕ)) (xs : List (Record n))
    (live : Window.mark g∈p.map Prod.fst) :
    (((blockTrace p xs).takeWhile (ahead g)).flatMap offered).toFinset⊆(entered p xs).toFinset := by
  induction p generalizing xs with
  | nil=>simp at live
  | cons q ps ih=>
    obtain ⟨j,t⟩:=q
    by_cases now : j=.mark g
    · subst j;simp [blockTrace,ahead]
    · have rest : Window.mark g∈ps.map Prod.fst := by simpa [Ne.symm now] using live
      have on : ahead (n:=n) g (.boundary j)=true := by
        cases j with
        | mark j=>simp [ahead];intro h;apply now;rw [h]
        | _=>rfl
      let rows:=(xs.take t).map (Op.arrival (some j))
      have scan (x) (h : x∈rows) : ahead g x=true := by
        obtain ⟨_,_,rfl⟩:=List.mem_map.mp h;rfl
      have emit (qs : List (Record n)) : (qs.map (Op.arrival (some j))).flatMap offered=qs := by
        induction qs <;> simp_all [offered]
      simp only [blockTrace,List.cons_append,List.takeWhile_cons,on,if_true,entered]
      rw [List.takeWhile_append_of_pos scan]
      simp only [List.flatMap_cons,offered,List.nil_append,List.flatMap_append,rows,emit,List.toFinset_append]
      intro v hv
      exact (mem_union.mp hv).elim (mem_union_left _) (fun h=>mem_union_right _ (ih _ rest h))

theorem physical_elapsed (G : GraphInput n) (c : CopyCode n k cap b) (χ : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (ss : List (Window k×Request)) (g : Fin k)
    (occurs : Window.mark g∈ss.map Prod.fst) (h : OriginalHistory n k cap b)
    (possible : h∈(originalHistoryLaw c χ guard ss G).support) :
    edgeSet ((beforeMark g h).flatMap eventRows).toFinset⊆edgeSet ((events h).flatMap trainingRows).toFinset := by
  obtain ⟨xs,_,hp⟩:=(PMF.mem_support_bind_iff _ _ _).mp possible
  obtain ⟨p,valid,can⟩:=(PMF.mem_support_bind_iff _ _ _).mp hp
  obtain ⟨hist,run,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp can
  have reach:=logged_trace c guard (tracedStart χ guard) [] (blockTrace p xs) (by
    intro h hh;obtain ⟨_,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hh;rfl) hist run
  simp only [List.nil_append] at reach
  have order:=(drawnPlan_spec ss G.records.card p valid).1
  have cb (e : PhysicalEvent n k cap b) : ahead g e.step=!(isMark g e) := by
    cases e with | mk op _ _ _ _=>cases op with
      | arrival=>rfl
      | boundary w=>cases w <;> simp [ahead,isMark]
  have ans (e : PhysicalEvent n k cap b) : offered e.step=eventRows e := by
    cases e with | mk op _ _ _ _=>cases op <;> rfl
  have eq : (((logged hist).takeWhile (ahead g)).flatMap offered)=
      ((hist.reverseEvents.reverse.takeWhile (fun e=>!(isMark g e))).flatMap eventRows) := by
    simp only [logged,List.takeWhile_map,List.flatMap_map,Function.comp_def,cb,ans]
  apply image_mono
  change ((hist.reverseEvents.reverse.takeWhile _).flatMap eventRows).toFinset⊆(hist.reverseEvents.reverse.flatMap trainingRows).toFinset
  rw [←eq,reach,history_prefix c χ guard p xs hist run]
  exact offered_before g p xs (order.symm ▸ occurs)

theorem ProgramRecipe.mark_in_schedule (a : ProgramRecipe O I W τ) (o : Fin O) (s : Fin (I+1)) :
    Window.mark (ProgramRecipe.first (W:=W) (τ:=τ) o s)∈a.schedule.map Prod.fst := by
  let d:=priceSlots W τ
  let g:=ProgramRecipe.first (W:=W) (τ:=τ) o s
  rw [a.schedule_order]
  apply List.mem_flatMap.mpr
  refine ⟨g,by simp,?_⟩
  have rem : g.val%d=0 := by simp [g,ProgramRecipe.first,groupID,slotID,d]
  unfold groupWindows
  rw [if_neg (not_not.mpr rem)];split <;> simp [g]

end MatchingPTAS.CausalCall
