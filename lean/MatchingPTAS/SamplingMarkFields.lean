import MatchingPTAS.SamplingDatedStage
import MatchingPTAS.SamplingStagePartition
import MatchingPTAS.SamplingSetLabels

/-! The initial physical marking interval censors exactly the endpoints
sampled from the full sparse graph, including its unread portion. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver UnknownLength PrefixOrders ClockHistory PriceRound EndpointSample Acquisition
open scoped Classical
variable {n k cap b m : ℕ}

theorem marked_fields (c : CopyCode n k cap b) (g : Fin k) (v : Record n→Vector Bool k)
    (xs : List (Record n)) (f : Frame n k cap b) :
    let out:=frameRows c (.mark g) v xs f
    out.colors=f.colors ∧ out.policies=f.policies ∧ out.scratch=f.scratch ∧ out.boxes=advance f.boxes v xs ∧
    (∀a : Fin k,a≠g → out.censors[a.val]=f.censors[a.val]) ∧
    ∀u,u∈out.censors[g.val] ↔ (u∈f.censors[g.val] ∨ ∃x∈xs,c.ref g (v x) x=true ∧ x.edge.Incident u) := by
  induction xs generalizing f with
  | nil=>simp [frameRows,advance]
  | cons x xs ih=>
    let nxt:=applyPhysical c (some (.mark g)) f (v x) x
    have h:=ih nxt
    have keep:=freeze_fields c (some (.mark g)) f (v x) x
    have boxes : nxt.boxes=saveVotes f.boxes (v x) x:=physical_boxes ..
    by_cases hit : c.ref g (v x) x=true
    · refine ⟨h.1.trans keep.1,h.2.1.trans keep.2,h.2.2.1.trans (by simp [nxt,applyPhysical,hit]),h.2.2.2.1.trans (by rw [boxes];rfl),?_,?_⟩
      · intro a ne
        have val : a.val≠g.val:=fun eq=>ne (Fin.ext eq)
        change (frameRows c (.mark g) v xs nxt).censors[a.val]=_
        rw [h.2.2.2.2.1 a ne];simp [nxt,applyPhysical,hit,val,Ne.symm val]
      · intro u
        change u∈(frameRows c (.mark g) v xs nxt).censors[g.val] ↔ _
        rw [h.2.2.2.2.2]
        simp [nxt,applyPhysical,hit,Edge.Incident]
        exact (show ∀(P Q R S : Prop),((P∨Q∨R)∨S) ↔ R∨(P∨Q)∨S by intro P Q R S;tauto) _ _ _ _
    · refine ⟨h.1.trans keep.1,h.2.1.trans keep.2,h.2.2.1.trans (by simp [nxt,applyPhysical,hit]),h.2.2.2.1.trans (by rw [boxes];rfl),?_,?_⟩
      · intro a ne
        change (frameRows c (.mark g) v xs nxt).censors[a.val]=_
        rw [h.2.2.2.2.1 a ne];simp [nxt,applyPhysical,hit]
      · intro u
        change u∈(frameRows c (.mark g) v xs nxt).censors[g.val] ↔ _
        rw [h.2.2.2.2.2];simp [nxt,applyPhysical,hit]

theorem given_mark_frame (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n↪Fin m)
    (tab : Fin m→EdgeTicket k D) (g : Fin k) (s out : Position n k cap b) (f : Frame n k cap b)
    (a : Fin m→Bool) (on : s.1.current=some f) (live : out.1.current≠none)
    (outcome : out∈(givenMark c guard D id tab g s a).support) :
    let V:=markedSubset (fun (x : Record n)=>id x.edge) s.2 a
    let r:=((visible c f g).filter (fun x=>a (id x.edge))).reverse
    let vote:=promisedVotes c f D id tab
    ∃xs∈orders V,out.2=s.2 \ V ∧
    out.1.current=some (frameRows c (.mark g) vote xs (fromMark f g r)) ∧
    guard (frameRows c (.mark g) vote xs (fromMark f g r))=true := by
  intro V r vote
  obtain ⟨xs,order,tail,visit⟩:=mark_witness c guard D id tab g s out a outcome
  have old : markOld c g s.1=visible c f g:=by simp [markOld,on]
  rw [old] at visit
  let hi:=markStart c guard g s.1 r
  let src:=fromMark f g r
  have supported : out.1∈(ticketOps c guard D id tab (xs.map (.arrival (some (.mark g)))) hi).support :=by
    simpa only [followingRows,staticRun,PMF.pure_bind] using visit
  have entered : hi.current≠none:=fun off=>live (stopped_persists c guard D id tab _ _ _ off supported)
  have before : hi.current=(if guard src then some src else none):=by simp [hi,markStart,on,boundaryFrame,recordEvent,src]
  have pass : guard src=true:=by by_contra no;exact entered (by rw [before];simp [no])
  have ok : hi.current=some src:=by rw [before,if_pos pass]
  have tr:=live_arrivals c guard D id tab (.mark g) xs src hi out.1 ok supported live
  have ended : out.1.current=some (frameRows c (.mark g) vote xs src):=by
    rw [tr];exact liveRead_final c _ _ _ _ _ ok
  refine ⟨xs,order,tail,ended,?_⟩
  by_cases empty : xs=[]
  · simpa [empty,frameRows] using pass
  · exact checked_nonempty c guard D id tab _ hi out.1 _ (by simpa using empty) supported ended

theorem mark_censor (c : CopyCode n k cap b) (g : Fin k) (f : Frame n k cap b) (vote : Record n→Vector Bool k)
    (U : Finset (Record n)) (id : Edge n↪Fin m) (a : Fin m→Bool) (xs : List (Record n))
    (order : xs∈orders (markedSubset (fun (x : Record n)=>id x.edge) U a))
    (ref : ∀q x,c.ref g q x=beforeHit g.val q) :
    let H:=edgeSet (tagged f.boxes vote g.val U)
    let old:=((visible c f g).filter (fun x=>a (id x.edge))).reverse
    (frameRows c (.mark g) vote xs (fromMark f g old)).censors[g.val]=
      coveredVertices (H.filter (fun e=>a (id e))) := by
  intro H old
  have stage:=marked_fields c g vote xs (fromMark f g old)
  ext u
  rw [stage.2.2.2.2.2,mem_coveredVertices]
  have prev : (fromMark f g old).censors[g.val]=killedBy old:=by simp [fromMark]
  have listEq (x) : x∈xs ↔ x∈U ∧ a (id x.edge)=true:=by
    rw [←List.mem_toFinset,order_set order];exact mem_filter
  rw [prev,killedBy_iff]
  simp only [old,List.mem_reverse,List.mem_filter,visible,maskRows,ref,listEq,
    H,edgeSet,tagged,mem_filter,mem_image,mem_union,List.mem_toFinset]
  constructor
  · rintro (⟨x,⟨⟨hx,hit⟩,time⟩,inc⟩|⟨x,⟨hx,time⟩,hit,inc⟩)
    · exact ⟨x.edge,⟨⟨x,Or.inl ⟨hx,hit⟩,rfl⟩,time⟩,inc⟩
    · exact ⟨x.edge,⟨⟨x,Or.inr ⟨hx,hit⟩,rfl⟩,time⟩,inc⟩
  · rintro ⟨e,⟨⟨x,prior|fresh,rfl⟩,time⟩,inc⟩
    · exact Or.inl ⟨x,⟨prior,time⟩,inc⟩
    · exact Or.inr ⟨x,⟨fresh.1,time⟩,fresh.2,inc⟩

theorem original_mark_censor (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (s out : Position n k cap b)
    (f term : Frame n k cap b) (a : Fin m→Bool) (ref : ∀q x,c.ref g q x=beforeHit g.val q)
    (on : s.1.current=some f) (done : out.1.current=some term)
    (sample : out∈(givenMark c guard D id tab g s a).support) :
    let vote:=promisedVotes c f D id tab
    let H:=edgeSet (tagged f.boxes vote g.val s.2)
    term.censors[g.val]=coveredVertices (H.filter (fun e=>a (id e))) ∧
    term.colors=f.colors ∧ term.policies=f.policies ∧ term.scratch=f.scratch ∧
    (∀j : Fin k,j≠g→term.censors[j.val]=f.censors[j.val]) := by
  intro vote H
  obtain ⟨xs,order,_,physical,_⟩:=given_mark_frame c guard D id tab g s out f a on (by simp [done]) sample
  obtain rfl:=Option.some.inj (done.symm.trans physical)
  have fields:=marked_fields c g vote xs (fromMark f g ((visible c f g).filter (fun x=>a (id x.edge))).reverse)
  refine ⟨mark_censor c g f vote s.2 id a xs order ref,fields.1,fields.2.1,fields.2.2.1,?_⟩
  intro j ne;rw [fields.2.2.2.2.1 j ne]
  simp [fromMark,show g.val≠j.val from fun h=>ne (Fin.ext h.symm)]

end MatchingPTAS.CausalCall
