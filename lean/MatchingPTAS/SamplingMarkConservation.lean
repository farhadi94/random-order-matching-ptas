import MatchingPTAS.SamplingMarkFields
import MatchingPTAS.CausalGuardedPrefix

noncomputable section
namespace MatchingPTAS.CausalCall
open Finset PrefixOrders Resources UnknownLength
open scoped Classical
variable {n k cap b m D : ℕ}

theorem mark_window_tags (c : CopyCode n k cap b) (g : Fin k) (f : Frame n k cap b)
    (v : Record n→Vector Bool k) (rr xs : List (Record n)) (U tail : Finset (Record n))
    (incoming : xs.toFinset∪tail=U) (unseen : ∀x∈U,x∉sourceRows f.boxes) :
    let last:=frameRows c (.mark g) v xs (fromMark f g rr)
    (∀j : Fin k,isStopped last.boxes[j.val]=false) → ∀q,tagged last.boxes v q tail=tagged f.boxes v q U := by
  intro last live q
  have bank : last.boxes=advance f.boxes v xs:=(marked_fields c g v xs (fromMark f g rr)).2.2.2.1
  have fit:=original_boxes_fit f.boxes v xs (by rw [←bank];exact live)
  have result:=tagged_after f.boxes v q xs tail.toList fit (fun x h=>unseen x (incoming ▸ mem_union_left _ (List.mem_toFinset.mpr h)))
  rw [List.toFinset_append,Finset.toList_toFinset,incoming] at result
  rw [bank];exact result

theorem mark_fixed_reference (G : GraphInput n) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (shape : ∀f,guard f=true→shapeGuard f=true) (g : Fin k) (s out : Position n k cap b)
    (f term : Frame n k cap b) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (a : Fin m→Bool)
    (valid : consumed G s) (on : s.1.current=some f) (done : out.1.current=some term)
    (sample : out∈(givenMark c guard D id tab g s a).support) (q : ℕ) :
    fixedReference c D q term id tab out.2=fixedReference c D q f id tab s.2 := by
  obtain ⟨xs,order,tail,physical,pass⟩:=given_mark_frame c guard D id tab g s out f a on (by simp [done]) sample
  obtain rfl:=Option.some.inj (done.symm.trans physical)
  let v:=promisedVotes c f D id tab
  let rr:=((visible c f g).filter (fun x=>a (id x.edge))).reverse
  let last:=frameRows c (.mark g) v xs (fromMark f g rr)
  have fields:=marked_fields c g v xs (fromMark f g rr)
  have votes : promisedVotes c last D id tab=v:=by
    unfold v promisedVotes;rw [show last.colors=f.colors from fields.1,show last.policies=f.policies from fields.2.1]
  have safe:=shape last pass
  have boxes (j : Fin k) : isStopped last.boxes[j.val]=false:=((of_decide_eq_true (p:=∀j : Fin k,scratchAlive last.scratch[j.val]=true ∧ isStopped last.boxes[j.val]=false) safe) j).2
  have union : xs.toFinset∪out.2=s.2:=by
    rw [order_set order,tail];ext x;simp only [mem_union,mem_sdiff,markedSubset,mem_filter];tauto
  have fresh (x) (hx : x∈s.2) : x∉sourceRows f.boxes:=by
    intro h;obtain ⟨j,hj⟩:=(sourceRows_iff ..).mp h
    exact (mem_sdiff.mp ((valid.2 f on j).1 x hj)).2 hx
  change edgeSet (tagged last.boxes (promisedVotes c last D id tab) q out.2)=_
  rw [votes,mark_window_tags c g f v rr xs s.2 out.2 union fresh boxes];rfl

end MatchingPTAS.CausalCall
