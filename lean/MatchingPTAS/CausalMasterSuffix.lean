import MatchingPTAS.CausalMasterHistory
import MatchingPTAS.CausalAcceptedSuffix

/-! From any freeze through EOF, a supported realization of the common
law processes each remaining original exactly once and retains the
frozen slot's accepted records. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset PrefixOrders UnknownLength
open scoped Classical
variable {n k cap b m : ℕ}

private theorem offered_append (xs ys : List (Op (Window k) (Record n))) :
    offeredRows (xs++ys)=offeredRows xs++offeredRows ys := by
  induction xs with
  | nil=>rfl
  | cons op xs ih=>cases op <;> simp only [List.cons_append,offeredRows,ih]

private theorem in_cell (w : Option (Window k)) (xs : List (Record n)) :
    offeredRows (xs.map (.arrival w))=xs:=by induction xs <;> simp_all [offeredRows]

private theorem followed (U V : Finset (Record n)) (hV : V⊆U) (xs ys : List (Record n))
    (hx : xs∈orders V) (hy : ys∈orders (U \ V)) : xs++ys∈orders U := by
  apply order_of
  · refine List.nodup_append.mpr ⟨order_nodup hx,order_nodup hy,?_⟩
    rintro x a y b rfl
    have mem : x∈V:=order_set hx ▸ List.mem_toFinset.mpr a
    exact (mem_sdiff.mp (order_set hy ▸ List.mem_toFinset.mpr b)).2 mem
  · rw [List.toFinset_append,order_set hx,order_set hy];ext x;simp only [mem_union,mem_sdiff]
    constructor
    · rintro (yes|yes);exact hV yes;exact yes.1
    · intro yes;by_cases seen : x∈V;exact Or.inl seen;exact Or.inr ⟨yes,seen⟩

theorem full_offer_order (id : Edge n↪Fin m) (ss : List (Window k×Request)) (st : Finset (Record n))
    (z) (can : z∈(prefixTape id ss st).support) (xs : List (Record n)) (hx : xs∈orders z.2) :
    offeredRows (z.1++xs.map (.arrival none))∈orders st := by
  induction ss generalizing st z with
  | nil=>simp [prefixTape] at can;subst z;simpa [in_cell] using hx
  | cons u ss ih=>
    obtain ⟨w,q⟩:=u
    obtain ⟨mark,_,step⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
    obtain ⟨ys,hys,remaining⟩:=(PMF.mem_support_bind_iff _ _ _).mp step
    obtain ⟨v,hv,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp remaining
    let V:=markedSubset (fun (x : Record n)=>id x.edge) st mark
    have part : ys∈orders V:=(PMF.mem_support_uniformOfFinset_iff _ _).mp hys
    have post:=ih _ v hv hx
    change offeredRows ((cellOps w ys++v.1)++xs.map (.arrival none))∈orders st
    rw [List.append_assoc,offered_append]
    change offeredRows (ys.map (.arrival (some w)))++offeredRows (v.1++xs.map (.arrival none))∈orders st
    rw [in_cell]
    exact followed _ V (filter_subset _ _) ys _ part post

theorem calendar_frozen (c : CopyCode n k cap b) (cut : ℕ) (id : Edge n↪Fin m)
    (ss : List (Window k×Request))
    (safe : ∀w∈ss.map Prod.fst,∀j : Fin k,j.val<cut→freezer w≠some (c.group j))
    (U : Finset (Record n)) (z) (can : z∈(prefixTape id ss U).support) (xs : List (Record n)) :
    ∀op∈z.1++xs.map (.arrival none),preservesPrefix c cut op := by
  have go (ys : List (Window k×Request)) (test : ∀w∈ys.map Prod.fst,∀j : Fin k,j.val<cut→freezer w≠some (c.group j))
      (st : Finset (Record n)) (v) (here : v∈(prefixTape id ys st).support) :
      ∀op∈v.1,preservesPrefix c cut op:=by
    induction ys generalizing st v with
    | nil=>simp [prefixTape] at here;subst v;simp
    | cons y ys ih=>
      obtain ⟨w,q⟩:=y
      obtain ⟨_,_,step⟩:=(PMF.mem_support_bind_iff _ _ _).mp here
      obtain ⟨zs,_,rem⟩:=(PMF.mem_support_bind_iff _ _ _).mp step
      obtain ⟨v,hv,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp rem
      intro op on;rcases List.mem_append.mp on with first|rest
      · rcases List.mem_cons.mp first with rfl|o
        · exact test _ List.mem_cons_self
        · obtain ⟨_,_,rfl⟩:=List.mem_map.mp o;trivial
      · exact ih (fun u hu=>test u (List.mem_cons_of_mem _ hu)) _ v hv op rest
  intro op inAll;rcases List.mem_append.mp inAll with old|last
  · exact go ss safe U z can op old
  · obtain ⟨_,_,rfl⟩:=List.mem_map.mp last;trivial

theorem original_suffix (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (id : Edge n↪Fin m)
    (D : ℕ) (tab : Fin m→EdgeTicket k D) (ss : List (Window k×Request)) (j : Fin k)
    (frozen : ∀w∈ss.map Prod.fst,∀u : Fin k,u.val<j.val+1→freezer w≠some (c.group u))
    (s : Position n k cap b) (z : Master n k cap b m D)
    (out : z∈((physicalRequests c guard D id tab ss s).bind (finishMaster c guard D id tab)).support) :
    z.1=tab ∧ ∃ops,offeredRows ops∈orders s.2 ∧ (∀o∈ops,preservesPrefix c (j.val+1) o) ∧
    z.2∈(fixedOps (tracedOp c guard) (ticketArrival c guard D) tab (ops.map (keyOp id)) s.1).support := by
  obtain ⟨endState,hend,done⟩:=(PMF.mem_support_bind_iff _ _ _).mp out
  rw [physicalRequests,prefix_ops_fixed] at hend
  obtain ⟨y,hy,run⟩:=(PMF.mem_support_bind_iff _ _ _).mp hend
  obtain ⟨f,hf,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp run
  obtain ⟨xs,hxs,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp done
  obtain ⟨last,hl,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp tail
  let endOps : List (Op (Window k) (Record n)):=xs.map (Op.arrival none)
  have legal : xs∈orders y.2:=(PMF.mem_support_uniformOfFinset_iff _ _).mp hxs
  refine ⟨rfl,y.1++endOps,full_offer_order id ss s.2 y hy xs legal,calendar_frozen c _ id ss frozen s.2 y hy xs,?_⟩
  have exec : last∈(staticRun c guard D id tab (y.1++endOps) (PMF.pure s.1)).support:=by
    rw [static_append,staticRun]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨f,hf,by simpa only [staticTail,staticRun,PMF.pure_bind,endOps] using hl⟩
  simpa only [staticRun,PMF.pure_bind] using exec

theorem original_kept (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (id : Edge n↪Fin m)
    (D : ℕ) (tab : Fin m→EdgeTicket k D) (ss : List (Window k×Request)) (j : Fin k)
    (frozen : ∀w∈ss.map Prod.fst,∀u : Fin k,u.val<j.val+1→freezer w≠some (c.group u))
    (s : Position n k cap b) (z : Master n k cap b m D)
    (out : z∈((physicalRequests c guard D id tab ss s).bind (finishMaster c guard D id tab)).support)
    (atFreeze last : Frame n k cap b) (start : s.1.current=some atFreeze) (alive : z.2.current=some last)
    (live : ∀u : Fin k,isStopped last.boxes[u.val]=false) (d : Departure n) (pol : atFreeze.policies[j.val]=some d)
    (causal : readsEarlier (c.candidate atFreeze.colors)) (input : Acquisition.Input n) (hash : Edge n→Bool)
    (agree : ∀e,tab (id e) j (indexRule D d e)=hash e)
    (read : input.suffix.toFinset⊆edgeSet (s.2.filter (fun x=>frozenGate c atFreeze D id tab j x))) :
    Acquisition.rawSelected input hash⊆edgeSet last.boxes[j.val].rows.toFinset := by
  obtain ⟨_,ops,all,freeze,visit⟩:=original_suffix c guard id D tab ss j frozen s z out
  have kept:=accepted_suffix_boxes c guard D id tab atFreeze last s.1 z.2 start alive live j d pol causal ops freeze visit
  rw [order_set all] at kept
  intro e good
  obtain ⟨he,yes⟩:=mem_filter.mp good
  exact kept (mem_filter.mpr ⟨read he,by simpa [agree] using yes⟩)

end MatchingPTAS.CausalCall
