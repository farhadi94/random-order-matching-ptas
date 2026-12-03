import MatchingPTAS.CausalJournalPath
import MatchingPTAS.CausalFreezeLedger
import MatchingPTAS.SamplingCapacityTrace

/-! An attained freeze on a physical prefix reads the same unread set,
frame and tickets as its unique certificate in the full journal.
Subsequent stops do not affect the certificate. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength
open scoped Classical
variable {n k cap b m D : ℕ}

theorem records_append (xs ys : List (Op (Window k) (Record n))) :
    offeredRows (xs++ys)=offeredRows xs++offeredRows ys := by
  induction xs with
  | nil=>rfl
  | cons op xs ih=>cases op <;> simp [offeredRows,ih]

theorem reached_receipt (G : GraphInput n) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (z : Master n k cap b m D) (g j : Fin k) (N : ℕ) (recipe : TestRecipe k b)
    (w : Edge n→ℕ) (r limit : ℕ) (γ : ℚ)
    (h before after : FullHistory n k cap b) (prior middle : List (Op (Window k) (Record n)))
    (fresh : .boundary (.mark g)∉prior) (unique : .boundary (.freeze g N)∉middle)
    (init : h.reverseEvents=[]) (outcome : before∈(ticketOps c guard D id z.1 (prior++(.boundary (.mark g)::middle)) h).support)
    (step : after∈(tracedOp c guard (.boundary (.freeze g N)) before).support)
    (later : ∃tail,z.2.reverseEvents.reverse=after.reverseEvents.reverse++tail)
    (s f : Frame n k cap b) (bef : before.current=some s) (done : after.current=some f)
    (paid : z∉freezeFault G c id g j N recipe w r limit γ) :
    let U:=G.records\(offeredRows (prior++(.boundary (.mark g)::middle))).toFinset
    (edgeSet (U.filter (fun x=>(promisedVotes c f D id z.1 x)[j.val]))).card≤limit := by
  intro U
  rw [ops_append] at outcome
  obtain ⟨a,head,ms⟩:=(PMF.mem_support_bind_iff _ _ _).mp outcome
  have al : a.current≠none:=fun off=>by simpa [bef] using stopped_persists c guard D id z.1 _ a before off ms
  obtain ⟨entry,on⟩:=Option.ne_none_iff_exists'.mp al
  rw [show (.boundary (.mark g)::middle)=[Op.boundary (.mark g)]++middle from rfl,ops_append] at ms
  obtain ⟨b,br,body⟩:=(PMF.mem_support_bind_iff _ _ _).mp ms
  obtain ⟨p⟩:=execution_slice c guard id z.1 prior h a head
  obtain ⟨q⟩:=execution_slice c guard id z.1 middle b before body
  have markStep : b∈(tracedOp c guard (.boundary (.mark g)) a).support:=by
    simpa only [ticketOps,List.map_cons,List.map_nil,keyOp,fixedOps,PMF.bind_pure] using br
  obtain ⟨mark,logM,sm,be,_⟩:=boundary_event c guard (.mark g) a b markStep
  obtain ⟨finish,logF,sf,_,ef⟩:=boundary_event c guard (.freeze g N) before after step
  obtain ⟨tail,extension⟩:=later
  have P : a.reverseEvents.reverse=p.rows:=by simpa [init] using p.journal
  have full : z.2.reverseEvents.reverse=p.rows++mark::(q.rows++finish::tail):=by
    rw [extension,logF,List.reverse_cons,q.journal,logM,List.reverse_cons,P];simp [List.append_assoc]
  have noMark (e) (he : e∈p.rows) : e.step≠.boundary (.mark g):=fun eq=>fresh (p.steps ▸ eq ▸ List.mem_map_of_mem (f:=PhysicalEvent.step) he)
  have noFreeze (e) (he : e∈q.rows) : e.step≠.boundary (.freeze g N):=fun eq=>unique (q.steps ▸ eq ▸ List.mem_map_of_mem (f:=PhysicalEvent.step) he)
  have found:=certificate_at G c id g j N recipe w z p.rows q.rows tail mark finish entry f full noMark sm noFreeze sf (be.trans on) (ef.trans done)
  have size:= (show (atFreeze c id z.1 g j recipe w entry f (unreadAt G p.rows) (unreadAt G (p.rows++mark::q.rows))).passes r limit γ
      from by by_contra no;exact paid ⟨_,found,no⟩).1
  have marker : eventRows mark=[]:=by cases mark with | mk op a b before after=>change op=.boundary (.mark g) at sm;subst op;rfl
  have unread : unreadAt G (p.rows++mark::q.rows)=U:=by
    simp only [unreadAt,U,List.flatMap_append,List.flatMap_cons,marker,List.nil_append,records_append,offeredRows,slice_records _ _ _ p,slice_records _ _ _ q]
  change (edgeSet ((unreadAt G (p.rows++mark::q.rows)).filter (fun x=>(promisedVotes c f D id z.1 x)[j.val]))).card≤limit at size
  rw [unread] at size;exact size

end MatchingPTAS.CausalCall
