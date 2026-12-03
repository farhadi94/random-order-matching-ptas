import MatchingPTAS.SamplingCalendarLife
import MatchingPTAS.SamplingStagePartition
import MatchingPTAS.SamplingTapeFinalCursor

/-! A supported physical sample with fixed dates implements the same cursor
transition as the label-indexed acquisition process. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver Concentration ClockHistory UnknownLength PriceRound PrefixOrders
open scoped Classical
variable {n k cap b m : ℕ}

structure Aligned (G : GraphInput n) (c : CopyCode n k cap b) (j : Fin k)
    (v : Record n→Vector Bool k) (base : Frame n k cap b) (U : Finset (Record n))
    (s : Position n k cap b) (cur : Cursor n) : Prop where
  witness : ∃f : Frame n k cap b,s.1.current=some f ∧ f.colors=base.colors ∧ f.censors=base.censors ∧
    f.policies=base.policies ∧ f.scratch[j.val]=.frozen cur.arrays ∧
    (∀d,tagged f.boxes v d s.2=tagged base.boxes v d U) ∧
    (∀x∈sourceRows f.boxes,x∈G.records ∧ x∉s.2)
  orig : s.2⊆G.records
  simple : cur.unread.Nodup
  remaining : cur.unread.toFinset=edgeSet (s.2.filter (fun x=>c.candidate base.colors j (v x) x))

def ExactCalendarScore (X : TrainingTest n m) (G : GraphInput n) (c : CopyCode n k cap b) (j : Fin k)
    (v : Record n→Vector Bool k) (base : Frame n k cap b) (U : Finset (Record n)) (N : ℕ) : Prop :=
  ∀l<N,∀(f : Frame n k cap b)(V : Finset (Record n))(rows : StageRecords n),
  f.colors=base.colors → f.censors=base.censors → (∀d,tagged f.boxes v d V=tagged base.boxes v d U) →
  V⊆G.records → (∀x∈sourceRows f.boxes,x∈G.records ∧ x∉V) →
  rows.first.toFinset⊆V → fits (votesOf v) (bankOf f.boxes) rows.first →
  (rows.observed c j f v).toFinset⊆tagged f.boxes v (c.group j).val rows.first.toFinset →
  c.degreeLimit j l=X.cfg.degreeLimit l ∧ ∀u,c.score f.colors f.censors (advance f.boxes v rows.first)
    j l (rows.observed c j f v) u=X.cfg.size l*refEstimate X.cfg l (rows.batch c j f v).reference u

set_option maxHeartbeats 1400000 in
theorem dated_cursor (X : TrainingTest n m) (G : GraphInput n) (c : CopyCode n k cap b) (j : Fin k)
    (guard : Frame n k cap b→Bool) (shape : ∀f,guard f=true→shapeGuard f=true) (D : ℕ)
    (tab : Fin m→EdgeTicket k D) (base : Frame n k cap b) (U : Finset (Record n)) (N i : ℕ) (lt : i<N)
    (s out next : Position n k cap b) (cur : Cursor n) (w z : Fin m→Fin (X.digits i)) :
    let v:=promisedVotes c base D X.code tab
    let ds:=physicalDates c X.code (c.group j) s w z
    (∀bits x,c.ref (c.group j) bits x=beforeHit (c.group j).val bits) →
    X.reference=clear base.censors[(c.group j).val] (edgeSet (tagged base.boxes v (c.group j).val U)) →
    ExactCalendarScore X G c j v base U N →
    Aligned G c j v base U s cur → SeenStage c guard D X.code tab (c.group j) i s out ds →
    next∈(physicalRequests c guard D X.code tab [(.close (c.group j) i,.boundary)] out).support →
    next.1.current≠none →
    Aligned G c j v base U next (X.successor i cur (fun e=>pairMark (w e)) (fun e=>degreeMark (z e))) := by
  intro v ds ref H scorer aligned seen close live
  obtain ⟨f,on,colors,censors,policies,prior,tags,held⟩:=aligned.witness
  have votes : promisedVotes c f D X.code tab=v:=by unfold v promisedVotes;rw [colors,policies]
  let rows : StageRecords n:=⟨ds.replay,seen.first,seen.second,seen.third⟩
  let done:=rows.read c j i f v
  have result:=dated_stage_frame c guard D X.code tab j i s out next ds f on seen close live
  rw [votes] at result
  obtain ⟨on',unread,passed⟩:=result
  have endOn : next.1.current=some done:=on'
  have endShape:=shape done (dated_close_guard c guard D X.code tab _ i out next done close endOn)
  have boxes (j' : Fin k) : isStopped done.boxes[j'.val]=false:=((of_decide_eq_true (p:=∀j' : Fin k, scratchAlive done.scratch[j'.val]=true ∧ isStopped done.boxes[j'.val]=false) endShape) j').2
  have room:=shape_reference_space c j i f rows.replay rows.first v (shape _ passed)
  have old : stageOld c (c.group j) s.1=(visible c f (c.group j)).filter (surviving f.censors[(c.group j).val]):=by simp [stageOld,on]
  have cand : ReadKind.candidates.recognizes c j f v=(fun x=>c.candidate base.colors j (v x) x):=by funext x;change c.candidate f.colors j _ _=_;rw [colors]
  have repr:=marker_representation c j f v s.2 (c.group j).val ref
  have marker : X.reference=edgeSet ((stageOld c (c.group j) s.1).toFinset ∪ s.2.filter (fun x=>ReadKind.reference.recognizes c j f v x)) := by
    rw [old,repr,censors,tags];exact H
  have proj:=project_stage_dates G X.code (stageOld c (c.group j) s.1) s.2 aligned.orig
    (ReadKind.reference.recognizes c j f v) (ReadKind.candidates.recognizes c j f v) X.reference cur.unread
    marker aligned.simple (by rw [cand];exact aligned.remaining) (fun e=>pairMark (w e)) (fun e=>degreeMark (z e))
    seen.first seen.second seen.third seen.firstOrder seen.secondOrder seen.thirdOrder
  have sample : (rows.batch c j f v).SameSample (clockBatch X.reference cur.unread X.code (fun e=>pairMark (w e)) (fun e=>degreeMark (z e))):=proj.1
  have part:=partition_dates (fun (x : Record n)=>X.code x.edge) (stageOld c (c.group j) s.1) s.2
    (fun e=>pairMark (w e)) (fun e=>degreeMark (z e)) seen.first seen.second seen.third seen.firstOrder seen.secondOrder seen.thirdOrder
  let allRows:=rows.first++rows.second++rows.third
  have union : allRows.toFinset∪ds.rest=s.2:=part.1
  have stepSub : allRows.toFinset⊆s.2:=union ▸ subset_union_left
  have restSub : ds.rest⊆s.2:=union ▸ subset_union_right
  have firstSub : rows.first.toFinset⊆s.2:=fun x h=>stepSub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_toFinset.mp h))))
  have newRows (x) (h : x∈s.2) : x∉sourceRows f.boxes:=fun hx=>(held x hx).2 h
  have oldReplay (x) (h : x∈rows.replay) : x∈visible c f (c.group j) := by
    have yy:=List.mem_filter.mp (List.mem_reverse.mp (show x∈((stageOld c (c.group j) s.1).filter _).reverse from h))
    rw [old] at yy;exact (List.mem_filter.mp yy.1).1
  have sc:=scorer i lt f s.2 rows colors censors tags aligned.orig held firstSub room.2 (reference_occurrences c j f v rows _ ref oldReplay)
  have room' : (rows.observed c j f v).length≤cap:=by simpa [StageRecords.observed] using room.1
  have ar:=stage_arrays c X.cfg j i f rows v cur.arrays prior room' sc.1 sc.2
  have progress:=frame_progress rows c j i f v
  have eqB : done.boxes=advance f.boxes v allRows:=previous_boxes rows c j i f v
  have allfit:=original_boxes_fit f.boxes v allRows (by rw [←eqB];exact boxes)
  refine ⟨⟨done,endOn,progress.1.trans colors,progress.2.2.trans censors,progress.2.1.trans policies,
    ar.trans (congrArg _ (step_same_sample X.cfg i cur.arrays sample)),?_,?_⟩,?_,(aligned.simple.filter _).filter _,?_⟩
  · intro d
    rw [unread];exact (stage_tags c j i f v rows s.2 ds.rest d union newRows boxes).trans (tags d)
  · intro x hx
    rw [eqB] at hx;rw [unread]
    rcases source_after f.boxes v allRows allfit x hx with prev|arrived
    · exact ⟨(held x prev).1,fun h=>(held x prev).2 (restSub h)⟩
    · have mem:=List.mem_toFinset.mpr arrived
      exact ⟨aligned.orig (stepSub mem),fun h=>Finset.disjoint_left.mp part.2 mem h⟩
  · rw [unread];exact restSub.trans aligned.orig
  · rw [unread]
    exact proj.2.trans (congrArg (fun (q : Record n→Bool)=>edgeSet (ds.rest.filter (fun x=>q x=true))) cand)

end MatchingPTAS.CausalCall
