import MatchingPTAS.CausalJournalPath
import MatchingPTAS.CausalFreezeLedger

/-! A supported request sequence writes just its own boundaries, and the
unread set calculated from the journal is the actual unread original set. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset PrefixOrders
open scoped Classical
variable {n k cap b m D : ℕ}

def controlOf : Op (Window k) (Record n)→Option (Window k)
  | .arrival _ _ => none
  | .boundary w => some w

private theorem only_rows (w : Option (Window k)) (xs : List (Record n)) :
    offeredRows (xs.map (.arrival w))=xs:=by induction xs <;> simp_all [offeredRows]

private theorem append_rows (xs ys : List (Op (Window k) (Record n))) :
    offeredRows (xs++ys)=offeredRows xs++offeredRows ys:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases x <;> simp [offeredRows,ih]

theorem prefix_unread (id : Edge n↪Fin m) (ss : List (Window k×Request)) (U : Finset (Record n))
    (r) (can : r∈(prefixTape id ss U).support) : U \ (offeredRows r.1).toFinset=r.2 := by
  have tail : r.2.toList∈orders r.2:=mem_orders.mpr (List.Perm.refl _)
  have all:=full_offer_order id ss U r can r.2.toList tail
  rw [append_rows,only_rows] at all
  have partition:=order_set all
  simp only [List.toFinset_append,Finset.toList_toFinset] at partition
  have dis:Disjoint (offeredRows r.1).toFinset r.2:=by
    apply disjoint_left.mpr;intro x hx hy
    exact (List.nodup_append.mp (order_nodup all)).2.2 x (List.mem_toFinset.mp hx) x (Finset.mem_toList.mpr hy) rfl
  rw [←partition,union_sdiff_left]
  exact sdiff_eq_left.mpr dis.symm

theorem prefix_controls (id : Edge n↪Fin m) (ss : List (Window k×Request)) (U : Finset (Record n))
    (r) (can : r∈(prefixTape id ss U).support) : r.1.filterMap controlOf=ss.map Prod.fst := by
  have blanks (w : Window k) (ys : List (Record n)) :
      (ys.map (Op.arrival (some w))).filterMap controlOf=[]:=by
    induction ys with
    | nil=>rfl
    | cons y ys ih=>simpa only [List.map_cons,List.filterMap_cons,controlOf] using ih
  induction ss generalizing U r with
  | nil=>simp [prefixTape] at can;subst r;rfl
  | cons q ss ih=>
    obtain ⟨w,q⟩:=q
    obtain ⟨_,_,step⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
    obtain ⟨ys,_,rest⟩:=(PMF.mem_support_bind_iff _ _ _).mp step
    obtain ⟨a,ha,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp rest
    simp only [cellOps,List.filterMap_append,List.filterMap_cons,controlOf,blanks,ih _ _ ha,List.cons_append,List.nil_append,List.map_cons]

theorem prefix_head (id : Edge n↪Fin m) (ss : List (Window k×Request)) (U : Finset (Record n)) (r)
    (can : r∈(prefixTape id ss U).support) : r.1.head?=ss.head?.map (fun w=>Op.boundary w.1) := by
  cases ss with
  | nil=>simp [prefixTape] at can;subst r;rfl
  | cons q ss=>
    obtain ⟨w,q⟩:=q
    obtain ⟨_,_,step⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
    obtain ⟨ys,_,rest⟩:=(PMF.mem_support_bind_iff _ _ _).mp step
    obtain ⟨a,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp rest
    rfl

structure JournalInterval (G : GraphInput n) (ss : List (Window k×Request)) (s out : Position n k cap b) where
  events : List (PhysicalEvent n k cap b)
  journal : out.1.reverseEvents.reverse=s.1.reverseEvents.reverse++events
  boundaries : events.filterMap (fun e=>controlOf e.step)=ss.map Prod.fst
  firstOp : events.head?.map PhysicalEvent.step=ss.head?.map (fun q=>Op.boundary q.1)
  startEnd : FrameChain s.1.current events out.1.current
  unseen : s.2 \ (events.flatMap eventRows).toFinset=out.2

theorem requests_interval (G : GraphInput n) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (t : Fin m→EdgeTicket k D) (ss : List (Window k×Request)) (s out : Position n k cap b)
    (go : out∈(physicalRequests c guard D id t ss s).support) : Nonempty (JournalInterval G ss s out) := by
  rw [physicalRequests,prefix_ops_fixed] at go
  obtain ⟨r,can,fin⟩:=(PMF.mem_support_bind_iff _ _ _).mp go
  obtain ⟨h,run,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp fin
  obtain ⟨q⟩:=execution_slice c guard id t r.1 s.1 h (by simpa only [staticRun,PMF.pure_bind] using run)
  refine ⟨⟨q.rows,q.journal,?_,?_,q.chain,?_⟩⟩
  · exact (by simpa only [List.filterMap_map,Function.comp_def] using (congrArg (List.filterMap controlOf) q.steps).trans (prefix_controls id ss s.2 r can))
  · rw [←List.head?_map,q.steps];exact prefix_head id ss s.2 r can
  · rw [slice_records _ _ _ q];exact prefix_unread id ss s.2 r can

theorem interval_unread (G : GraphInput n) (ss : List (Window k×Request)) (s out : Position n k cap b)
    (q : JournalInterval G ss s out) (old : unreadAt G s.1.reverseEvents.reverse=s.2) :
    unreadAt G out.1.reverseEvents.reverse=out.2 := by
  rw [←q.unseen,←old,q.journal]
  simp only [unreadAt,List.flatMap_append,List.toFinset_append,sdiff_sdiff];rfl

end MatchingPTAS.CausalCall
