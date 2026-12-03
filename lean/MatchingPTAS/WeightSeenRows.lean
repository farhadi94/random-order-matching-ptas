import MatchingPTAS.WeightRunningWidthRun

/-! Every saved original fraction is one of the original records already read.
Its fields fit the width stored alongside the actual visited directory. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength WeightSparseBank
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

theorem scan_rows_from (hb:1<b) (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v) (B S:ℕ)
    (c:ChildReader A) (s:WordState b A) (x:Record n) :
    ∀z∈(scanDispatch hb r sc ids B S c.resident c.start c.step s x).support,
      ∀y∈z.value.2,y=x ∨ y∈s.2:=by
  intro z hz
  obtain ⟨after,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hz
  intro y hy
  change y∈(carryRows ids (gather r sc after.value v).result s.2 x).result at hy
  rw [(carry_rows ids _ s.2 x).1] at hy
  obtain hx|hOld:=List.mem_cons.mp (List.mem_filter.mp hy).1
  · exact Or.inl hx
  · exact Or.inr (List.mem_filter.mp hOld).1

theorem seen_rows_from (hb:1<b) (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v)
    (S:ℕ) (c:ChildReader A) (xs:List (InputFraction n)) :
    ∀z∈(seenPrefix hb r sc ids S c xs).2.support,∀y∈z.value.2,
      ∃x∈xs,x.record=y:=by
  induction xs using List.reverseRecOn with
  |nil=>
    intro z hz
    let start:MeteredChild (WordState b A):=⟨(emptyDirectory b A.core.State,[]),routeStorage b 0 n,0,routeStorage b 0 n⟩
    have beginEq:(seenPrefix hb r sc ids S c []).2=PMF.pure (seenStart start):=PMF.pure_map ..
    rw [beginEq] at hz
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hz
    intro y hy
    exact False.elim (List.not_mem_nil hy)
  |append_singleton ys x ih=>
    let prev:=seenPrefix hb r sc ids S c ys
    let now:=(widenSeen prev.1 x.width).result
    have endEq:seenPrefix hb r sc ids S c (ys++[x])=seenStep hb r sc ids S c prev x:=by simp [prev,seenPrefix]
    intro z hz
    rw [endEq] at hz
    change z∈(prev.2.bind (fun old=>(scanDispatch hb r sc ids now S c.resident c.start c.step old.value x.decoded).map
      (fun later=>seenArrival prev.1 x.width old (wordCharge x v later)))).support at hz
    obtain ⟨old,oldSeen,lead⟩:=(PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨later,hLater,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp lead
    intro y hy
    change y∈later.value.2 at hy
    rcases scan_rows_from hb r sc ids now S c old.value x.decoded later hLater y hy with new|held
    · exact ⟨x,by simp,x.decoded_record.symm.trans new.symm⟩
    · obtain ⟨u,hu,same⟩:=ih old oldSeen y held
      exact ⟨u,List.mem_append_left _ hu,same⟩

theorem seen_rows_fit (hb:1<b) (r:ResidentPlan D) (sc:ResidentScan r) (ids:n≤2^v)
    (S:ℕ) (c:ChildReader A) (xs:List (InputFraction n)) :
    ∀z∈(seenPrefix hb r sc ids S c xs).2.support,∀y∈z.value.2,
      recordBound (seenPrefix hb r sc ids S c xs).1 y:=by
  intro z hz y hy
  obtain ⟨x,hx,same⟩:=seen_rows_from hb r sc ids S c xs z hz y hy
  exact same ▸ stream_prefix_fits hb r sc ids S c xs x hx

end MatchingPTAS.WeightBlocks

#print axioms MatchingPTAS.WeightBlocks.seen_rows_fit
