import MatchingPTAS.SamplingMarkFields
import MatchingPTAS.CausalFreshOuter
import MatchingPTAS.CausalGuardedPrefix
import MatchingPTAS.CausalCallReplay

/-! Equality between the mark read from the physical journal at EOF and
the subset of original archive edges assigned to this marking window.
It includes both earlier retained rows and first-time arrivals. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources UnknownLength Finset PrefixOrders
open scoped Classical
variable {n k cap b m : ℕ}

def journalMarks (c : CopyCode n k cap b) (g : Fin k) (h : FullHistory n k cap b) :=
  (h.reverseEvents.reverse.flatMap (markerRows c g)).toFinset

theorem journal_record (c : CopyCode n k cap b) (g : Fin k) (h : FullHistory n k cap b) op rows votes after :
    journalMarks c g (recordEvent h op rows votes after)=journalMarks c g h∪
      (markerRows c g ⟨op,rows,votes,h.current,after⟩).toFinset := by
  simp [journalMarks,recordEvent]

theorem journal_colors (c : CopyCode n k cap b) (g : Fin k) (χ : Vector (Finset (Fin n)) b) (h : FullHistory n k cap b) :
    journalMarks c g (historyColors χ h)=journalMarks c g h := by
  have own (u : PhysicalEvent n k cap b) : markerRows c g (eventColors χ u)=markerRows c g u := rfl
  simp [journalMarks,historyColors,←List.map_reverse,List.flatMap_map,Function.comp_def,own]

theorem journal_read_mark (c : CopyCode n k cap b) (g : Fin k) (vote : Record n→Vector Bool k)
    (xs : List (Record n)) (f : Frame n k cap b) (h : FullHistory n k cap b) :
    journalMarks c g (liveRead c (.mark g) vote xs f h)=
      journalMarks c g h∪(xs.filter (fun x=>c.ref g (vote x) x)).toFinset := by
  induction xs generalizing f h with
  | nil=>simp [liveRead]
  | cons x xs ih=>
    rw [liveRead,ih,journal_record]
    by_cases yes : c.ref g (vote x) x=true
    · ext v;simp [markerRows,yes,or_assoc,List.filter_cons]
    · simp [markerRows,yes,List.filter_cons]

theorem original_mark_journal (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (s out : Position n k cap b)
    (f : Frame n k cap b) (a : Fin m→Bool) (on : s.1.current=some f) (live : out.1.current≠none)
    (outcome : out∈(givenMark c guard D id tab g s a).support) (ref : ∀q x,c.ref g q x=beforeHit g.val q) :
    edgeSet (journalMarks c g out.1)=edgeSet (journalMarks c g s.1)∪
      (fixedReference c D g.val f id tab s.2).filter (fun e=>a (id e)) := by
  let r:=((visible c f g).filter (fun x=>a (id x.edge))).reverse
  let hi:=markStart c guard g s.1 r
  let src:=fromMark f g r
  let vote:=promisedVotes c f D id tab
  obtain ⟨xs,order,_,visit⟩:=mark_witness c guard D id tab g s out a outcome
  rw [show markOld c g s.1=visible c f g by simp [markOld,on]] at visit
  have supported : out.1∈(ticketOps c guard D id tab (xs.map (.arrival (some (.mark g)))) hi).support :=by
    simpa only [followingRows,staticRun,PMF.pure_bind] using visit
  have entered : hi.current≠none:=fun off=>live (stopped_persists c guard D id tab _ _ _ off supported)
  have before : hi.current=(if guard src then some src else none):=by simp [hi,markStart,on,boundaryFrame,recordEvent,src]
  have pass : guard src=true:=by by_contra no;exact entered (by rw [before];simp [no])
  have ok : hi.current=some src:=by rw [before,if_pos pass]
  have write:=live_arrivals c guard D id tab (.mark g) xs src hi out.1 ok supported live
  rw [write,journal_read_mark]
  have same : promisedVotes c src D id tab=vote:=rfl
  have old : journalMarks c g hi=journalMarks c g s.1∪r.toFinset:=by
    simp [hi,markStart,on,boundaryFrame,journal_record,markerRows]
  rw [old,same]
  have seen (x : Record n) : x∈xs ↔ x∈s.2 ∧ a (id x.edge)=true:=by
    rw [←List.mem_toFinset,order_set order];exact mem_filter
  have labels : r.toFinset∪(xs.filter (fun x=>c.ref g (vote x) x)).toFinset=
      markedRecords (tagged f.boxes vote g.val s.2) id a:=by
    ext x
    simp only [r,visible,List.mem_toFinset,List.mem_reverse,List.mem_filter,mem_union,seen,markedRecords,
      mem_filter,tagged,maskRows,ref]
    tauto
  rw [Finset.union_assoc,labels]
  have distribute (A B : Finset (Record n)) : edgeSet (A∪B)=edgeSet A∪edgeSet B:=Finset.image_union _ _
  rw [distribute,marked_edgeSet]
  rfl

end MatchingPTAS.CausalCall
