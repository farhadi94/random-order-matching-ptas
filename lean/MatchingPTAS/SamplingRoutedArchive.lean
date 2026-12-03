import MatchingPTAS.SamplingFullJournal
import MatchingPTAS.ResourceFrameGuard

/-! A live numbered box contains every physically qualifying suffix edge
whose own stamped ticket is positive. Earlier unrelated votes may be
present in the box. The statement uses the same full marked trace as
the window extraction. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength SamplingDriver Acquisition Sampling PriceRound
open scoped Classical
variable {n k cap b W : ℕ}

private theorem after_member (c : Fin k) (h : OriginalHistory n k cap b) {ev : PhysicalEvent n k cap b}
    (he : ev∈afterFreeze c h) : ev∈h.history.reverseEvents := by
  have prior : ev∈events h := by
    exact List.dropWhile_subset _ (List.mem_of_mem_drop he)
  exact List.mem_reverse.mp prior

private theorem offered_survive {A : Type*} (xs : List A) (box : Box A cap)
    (good : isStopped (xs.foldl Box.offer box)=false) :
    isStopped box=false ∧ ∀x,x∈xs ∨ x∈box.rows → x∈(xs.foldl Box.offer box).rows := by
  induction xs generalizing box with
  | nil=>exact ⟨good,fun _ h=>h.elim (by simp) id⟩
  | cons x xs ih=>
    obtain ⟨step,remain⟩:=ih (box.offer x) good
    cases box with
    | stopped=>simp [Box.offer,isStopped] at step
    | live seen h=>
      by_cases room : seen.length<cap
      · refine ⟨rfl,?_⟩
        intro e he
        apply remain
        rcases he with born|old
        · rcases List.mem_cons.mp born with eq|tail
          · exact Or.inr (by simp [Box.offer,room,Box.rows,eq])
          · exact Or.inl tail
        · exact Or.inr (by simp only [Box.offer,room,dif_pos,Box.rows,List.mem_cons];exact Or.inr old)
      · simp [Box.offer,isStopped,room] at step

theorem original_boxes (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (windows : List (Window k×Request)) (G : GraphInput n)
    (h : OriginalHistory n k cap b) (possible : h∈(originalHistoryLaw c colors guard windows G).support) :
    BoxesCorrect (fullJournal h.history) := by
  obtain ⟨xs,_,g⟩:=(PMF.mem_support_bind_iff _ _ _).mp possible
  obtain ⟨plan,_,g⟩:=(PMF.mem_support_bind_iff _ _ _).mp g
  obtain ⟨past,run,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp g
  subst h
  exact full_boxes c colors guard (blockTrace plan xs) past run

theorem observed_votes_kept (c : CopyCode n k cap b) (h : OriginalHistory n k cap b) (f : Frame n k cap b)
    (frame : h.history.current=some f) (journal : BoxesCorrect (fullJournal h.history)) (j : Fin k)
    (live : isStopped f.boxes[j.val]=false) (bits : Edge n→Bool)
    (votes : ∀ev∈afterFreeze (c.group j) h,∀e∈candidateRow c j ev,bits e=true →
       ∃(x : Record n) (ticket : Vector Bool k) (window : Option (Window k)),
         ev.step=.arrival window x ∧ ev.votes=some ticket ∧ ticket[j.val]=true ∧ x.edge=e) :
    rawSelected (acquisitionInput c j h) bits⊆edgeSet f.boxes[j.val].rows.toFinset := by
  intro e he
  obtain ⟨present,on⟩:=mem_filter.mp he
  obtain ⟨ev,when,hRow⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp present)
  obtain ⟨x,ticket,window,arr,someT,yes,id⟩:=votes ev when e hRow on
  have logged : (ticket,x)∈(fullJournal h.history).2 := List.mem_filterMap.mpr
    ⟨ev,after_member _ _ when,by simp [eventVote,arr,someT]⟩
  have offered : x∈yesRows j (fullJournal h.history).2 :=
    List.mem_map.mpr ⟨(ticket,x),List.mem_filter.mpr ⟨List.mem_reverse.mpr logged,yes⟩,rfl⟩
  have eq:=journal f frame j
  have stored := (offered_survive (yesRows j (fullJournal h.history).2)
    (.live [] (by simp) : Box (Record n) cap) (eq ▸ live)).2 x (Or.inl offered)
  exact mem_image.mpr ⟨x,List.mem_toFinset.mpr (eq.symm ▸ stored),id⟩

theorem restrict_kept_slot (s : InnerSeries n k cap W) (hW : 0<W) (τ : ℝ) (i : ℕ) (p : Test W τ)
    (j : Fin k) (d : Input n) (hash : Edge n→Bool) (hard : ℕ)
    (source : d.suffix.toFinset⊆(s.J i).filter (fun e=>publicTest (s.data hW i) τ p e))
    (physical : rawSelected d hash⊆edgeSet s.boxes[j.val].rows.toFinset) :
    returned hard d hash⊆edgeSet (s.eligibleSlot hW τ i p j) := by
  intro e he
  have hRaw : e∈rawSelected d hash := by
    unfold returned at he;rw [archive_exact] at he
    split at he
    · exact he
    · simp at he
  obtain ⟨x,hx,eq⟩:=mem_image.mp (physical hRaw)
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,eq ▸ source (mem_filter.mp hRaw).1⟩,eq⟩

end MatchingPTAS.CausalCall
