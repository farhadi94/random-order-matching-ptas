import MatchingPTAS.SamplingMarkFields
import MatchingPTAS.SamplingCalendarAgreement

/-! At the end of the initial marking interval the ideal unread list
and the fixed tagged sparse graphs have operational representatives. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver UnknownLength PrefixOrders ClockHistory PriceRound EndpointSample Acquisition
open scoped Classical
variable {n k cap b m : ℕ}

theorem marked_origin (G : GraphInput n) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (shape : ∀f,guard f=true→shapeGuard f=true) (D : ℕ) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (j : Fin k) (s out : Position n k cap b) (f : Frame n k cap b) (a : Fin m→Bool)
    (ref : ∀q x,c.ref (c.group j) q x=beforeHit (c.group j).val q) (valid : consumed G s) (on : s.1.current=some f)
    (arrays : f.scratch[j.val]=.frozen (initial n)) (live : out.1.current≠none)
    (outcome : out∈(givenMark c guard D id tab (c.group j) s a).support) :
    let g:=c.group j
    let v:=promisedVotes c f D id tab
    let H:=edgeSet (CausalCall.tagged f.boxes v g.val s.2)
    let J:=edgeSet (s.2.filter (fun x=>c.candidate f.colors j (v x) x))
    ∀apart : Disjoint H J,let E:=Labels.fromSets H J apart id
    let rh:=fun t=>a (id (E.marker t))
    let rj:=fun t=>a (id (E.candidate t))
    ∃f' : Frame n k cap b,out.1.current=some f' ∧ f'.colors=f.colors ∧ f'.policies=f.policies ∧
    (∀u : Fin k,u≠g→f'.censors[u.val]=f.censors[u.val]) ∧
    f'.censors[g.val]=coveredVertices (hits E.marker rh) ∧
    (∀d,CausalCall.tagged f'.boxes v d out.2=CausalCall.tagged f.boxes v d s.2) ∧
    E.H rh=clear f'.censors[g.val] (edgeSet (CausalCall.tagged f'.boxes v g.val out.2)) ∧
    Aligned G c j v f' out.2 out ⟨initial n,E.unread rj⟩ := by
  intro g v H J apart E rh rj
  obtain ⟨xs,order,tail,ended,pass⟩:=given_mark_frame c guard D id tab g s out f a on live outcome
  let U:=s.2
  let V:=markedSubset (fun (x : Record n)=>id x.edge) U a
  let r:=((visible c f g).filter (fun x=>a (id x.edge))).reverse
  let next:=frameRows c (.mark g) v xs (fromMark f g r)
  have step:=marked_fields c g v xs (fromMark f g r)
  have shapeEnd:=shape next pass
  have box : next.boxes=advance f.boxes v xs:=step.2.2.2.1
  have fits:=original_boxes_fit f.boxes v xs (by
    rw [←box];intro z;exact ((of_decide_eq_true (p:=∀u : Fin k,scratchAlive next.scratch[u.val]=true ∧ isStopped next.boxes[u.val]=false) shapeEnd) z).2)
  have pre (x) (hx : x∈sourceRows f.boxes) : x∈G.records ∧ x∉s.2:=by
    obtain ⟨z,h⟩:=(sourceRows_iff ..).mp hx
    exact mem_sdiff.mp ((valid.2 f on z).1 x h)
  have date : xs.toFinset=V:=order_set order
  have head : V⊆U:=filter_subset ..
  have fresh (x) (hx : x∈xs) : x∉sourceRows f.boxes:=fun h=>(pre x h).2 (head (date ▸ List.mem_toFinset.mpr hx))
  have union : xs.toFinset∪out.2=U:=by rw [date,tail];ext x;simp only [mem_union,mem_sdiff];exact ⟨fun h=>h.elim (fun y=>head y) And.left,fun h=>by by_cases y : x∈V <;> tauto⟩
  have tags (d) : tagged next.boxes v d out.2=tagged f.boxes v d U:=by
    have t:=tagged_after f.boxes v d xs out.2.toList fits fresh
    rw [List.toFinset_append,Finset.toList_toFinset,union] at t
    rw [box];exact t
  have hitsEq : hits E.marker rh=H.filter (fun e=>a (id e)):=Labels.indexed_dates H (fun e=>a (id e))
  have kills : next.censors[g.val]=coveredVertices (hits E.marker rh):=by
    rw [hitsEq];exact mark_censor c g f v U id a xs order ref
  have held (x) (hx : x∈sourceRows next.boxes) : x∈G.records ∧ x∉out.2:=by
    rw [box] at hx;rw [tail]
    rcases source_after f.boxes v xs fits x hx with old|taken
    · exact ⟨(pre x old).1,fun h=>(pre x old).2 (mem_sdiff.mp h).1⟩
    · have yes : x∈V:=date ▸ List.mem_toFinset.mpr taken
      exact ⟨valid.1 (head yes),fun h=>(mem_sdiff.mp h).2 yes⟩
  refine ⟨next,ended,step.1,step.2.1,?_,kills,tags,?_,?_⟩
  · intro z ne;rw [step.2.2.2.2.1 z ne];simp [fromMark,ne,show z.val≠g.val from fun h=>ne (Fin.ext h),show g.val≠z.val from fun h=>ne (Fin.ext h.symm)]
  · calc
      E.H rh=clear (coveredVertices (hits E.marker rh)) (univ.image E.marker):=(after_hits E.marker rh).symm
      _=clear (coveredVertices (hits E.marker rh)) H:=congrArg _ (Labels.reference_labels H J apart id)
      _=clear next.censors[g.val] (edgeSet (tagged next.boxes v g.val out.2)):=by rw [tags,kills]
  · refine ⟨⟨next,ended,rfl,rfl,rfl,?_,fun d=>rfl,held⟩,?_,E.unread_simple rj,?_⟩
    · exact (congrArg (fun ar : Vector (WorkSlot n cap) k=>ar[j.val]) step.2.2.1).trans arrays
    · rw [tail];exact (sdiff_subset ..).trans valid.1
    · have left := Labels.indexed_unread H J apart id (fun e=>a (id e))
      change (E.unread rj).toFinset=_
      rw [left,tail,step.1]
      ext e;simp only [J,edgeSet,mem_filter,mem_image,mem_sdiff,markedSubset]
      constructor
      · rintro ⟨⟨x,⟨hx,q⟩,rfl⟩,off⟩
        exact ⟨x,⟨⟨hx,fun h=>by simp [off] at h⟩,q⟩,rfl⟩
      · rintro ⟨x,⟨⟨hx,skipped⟩,q⟩,rfl⟩
        exact ⟨⟨x,⟨hx,q⟩,rfl⟩,by cases b : a (id x.edge) <;> simp_all⟩

end MatchingPTAS.CausalCall
