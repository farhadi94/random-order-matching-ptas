import MatchingPTAS.CausalTerminalFields
import MatchingPTAS.CausalMarkerSchedule
import MatchingPTAS.SamplingMarkConservation

/-! The graph exposed before drawing the marker is the terminal prefix
archive. This identification is unchanged by revealing later colors. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources PrefixOrders UnknownLength
open scoped Classical
variable {n k cap b m D : ℕ}

theorem reference_prefix_colors (c : CopyCode n k cap b) (id : Edge n↪Fin m)
    (tab : Fin m→EdgeTicket k D) (cut : ℕ) (f : Frame n k cap b) (U : Finset (Record n))
    (χ : Vector (Finset (Fin n)) b) (causal : ∀v,readsEarlier (c.candidate v))
    (old : ∀j : Fin k,j.val<cut→c.candidate f.colors j=c.candidate χ j) :
    fixedReference c D cut (recolor χ f) id tab U=fixedReference c D cut f id tab U := by
  let p:=Vector.ofFn (fun j : Fin k=>if j.val<cut then f.policies[j.val] else none)
  let ghost:Frame n k cap b:={f with policies:=p}
  have eq (j : Fin k) (hj : j.val<cut) : f.policies[j.val]=p[j.val]:=by simp [p,hj]
  have vote (col : Vector (Finset (Fin n)) b) (x : Record n) :
      beforeHit cut (promisedVotes c (recolor col f) D id tab x)=
      beforeHit cut (promisedVotes c (recolor col ghost) D id tab x):=
    before_agrees cut _ _ (older_tickets_preserved D cut (c.candidate col) (causal col) f.policies p x _ _ eq (fun _ _=>rfl))
  have all (x : Record n) : promisedVotes c ghost D id tab x=promisedVotes c (recolor χ ghost) D id tab x:=by
    apply fixed_votes_recolor
    intro j active v
    have earlier : j.val<cut:=by
      by_contra h;exact active (by simp [ghost,p,h])
    exact congrFun (congrFun (old j earlier) v) x
  have labels (x : Record n) : beforeHit cut (promisedVotes c (recolor χ f) D id tab x)=beforeHit cut (promisedVotes c f D id tab x):=by
    rw [vote χ x,←all x]
    exact (vote f.colors x).symm
  unfold fixedReference tagged
  congr 2
  ext x
  simp only [mem_filter,labels]

theorem terminal_prefix_graph (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (late : List (Window k×Request))
    (keeps : ∀w∈late.map Prod.fst,∀j : Fin k,j.val<g.val→freezer w≠some (c.group j))
    (s : Position n k cap b) (f last : Frame n k cap b) (on : s.1.current=some f)
    (causal : readsEarlier (c.candidate f.colors)) (z : Master n k cap b m D) (alive : z.2.current=some last)
    (live : ∀j : Fin k,isStopped last.boxes[j.val]=false)
    (run : z∈((physicalRequests c guard D id tab late s).bind (finishMaster c guard D id tab)).support) :
    prefixGraph last.boxes g.val=fixedReference c D g.val f id tab s.2 := by
  obtain ⟨p,hp,xs,hxs,path⟩:=calendar_tail_witness c guard id tab late s z run
  have all:=full_offer_order id late s.2 p hp xs hxs
  have same:=live_reference_boxes c guard D g.val id tab f s.1 z.2 on causal _
    (calendar_frozen c g.val id late keeps s.2 p hp xs) path last alive live
  rwa [order_set all] at same

theorem terminal_original_archive (G : GraphInput n) (c : CopyCode n k cap b) (id : Edge n↪Fin m)
    (tab : Fin m→EdgeTicket k D) (g : Fin k) (late : List (Window k×Request))
    (keeps : ∀w∈late.map Prod.fst,∀j : Fin k,j.val<g.val→freezer w≠some (c.group j))
    (s y : Position n k cap b) (f term post last : Frame n k cap b) (on : s.1.current=some f)
    (passed : y.1.current=some term) (h : FullHistory n k cap b) (beg : h.current=some post)
    (valid : consumed G s) (marks : Fin m→Bool) (sample : y∈(givenMark c shapeGuard D id tab g s marks).support)
    (changeColor : fixedReference c D g.val post id tab y.2=fixedReference c D g.val term id tab y.2)
    (causal : readsEarlier (c.candidate post.colors)) (z : Master n k cap b m D) (alive : z.2.current=some last)
    (live : ∀j : Fin k,isStopped last.boxes[j.val]=false)
    (run : z∈((physicalRequests c shapeGuard D id tab late (h,y.2)).bind (finishMaster c shapeGuard D id tab)).support) :
    prefixGraph last.boxes g.val=fixedReference c D g.val f id tab s.2 := by
  rw [terminal_prefix_graph c shapeGuard id tab g late keeps (h,y.2) post last beg causal z alive live run,changeColor]
  exact mark_fixed_reference G c shapeGuard (fun _ h=>h) g s y f term id tab marks valid on passed sample g.val

end MatchingPTAS.CausalCall
