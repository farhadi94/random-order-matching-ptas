import MatchingPTAS.SamplingCapacityGroups

noncomputable section
namespace MatchingPTAS.CausalCall
open Resources UnknownLength OuterCut PriceRound Acquisition Finset PrefixOrders
open scoped Classical
variable {W m D : ℕ} {τ : ℚ}

/-- If every attained price certificate passes, the known-length shape guard
has a live terminal frame. Every permanent slot also respects its individual
rank-scaled bound. -/
theorem TuningInput.certified_final (t : TuningInput W τ) (I n r : ℕ) (small:r≤n)
    (G : GraphInput n) (unit : Record n→ℕ) (id : Edge n↪Fin m) (w : Edge n→ℕ) :
    let a:=t.program I n scoreDen
    let cap:=t.capacity I n
    let c:=a.code (cap:=cap) unit
    ∀(z : Master n a.K cap a.B m D) (colors : PMF (Vector (Finset (Fin n)) a.B)),
    z∈(masterLaw c colors shapeGuard a.schedule G id D).support →
    (∀j:Fin a.K,z∉t.priceFault I n cap m D G id w unit r j) →
    ∃f,z.2.current=some f ∧ ∀j : Fin a.K,(slotEdges f.boxes j).card≤t.slotLimit I r j := by
  intro a cap c z colors run good
  obtain ⟨tab,_,one⟩:=(PMF.mem_support_bind_iff _ _ _).mp run
  obtain ⟨init,ready,step⟩:=(PMF.mem_support_bind_iff _ _ _).mp one
  obtain ⟨p,depart,fin⟩:=(PMF.mem_support_bind_iff _ _ _).mp step
  obtain ⟨xs,hxs,snap⟩:=(PMF.mem_support_bind_iff _ _ _).mp fin
  obtain ⟨u,hu,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp snap
  obtain ⟨χ,_,initial⟩:=(PMF.mem_support_map_iff _ _ _).mp ready
  have pass : shapeGuard (emptyFrame χ : Frame n a.K cap a.B)=true:=decide_eq_true (modes_shape c _ _ (live_initial c χ))
  have blank : init.current=some (emptyFrame χ):=by rw [←initial];simp [pass]
  rw [physicalRequests,prefix_ops_fixed] at depart
  obtain ⟨q,hq,occur⟩:=(PMF.mem_support_bind_iff _ _ _).mp depart
  obtain ⟨v,hv,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp occur
  have raw:=full_offer_order id a.schedule G.records q hq xs ((PMF.mem_support_uniformOfFinset_iff _ _).mp hxs)
  let ops:=q.1++xs.map (Op.arrival none)
  have ctrl : ops.filterMap controlOf=a.schedule.map Prod.fst:=by
    rw [List.filterMap_append,prefix_controls id a.schedule G.records q hq,List.filterMap_map];simp [controlOf]
  have path : u∈(ticketOps c shapeGuard D id tab ops init).support:=by
    rw [ops_append];apply (PMF.mem_support_bind_iff _ _ _).mpr
    exact ⟨v,by simpa only [staticRun,PMF.pure_bind] using hv,by simpa only [staticTail,staticRun,PMF.pure_bind] using hu⟩
  obtain ⟨f,ef,state⟩:=t.certified_ops I n r small G unit id w (tab,u) init u χ ops a.K (initial_log _ _ _ ready) blank
    (by rw [ctrl]) (fun _ _ _ j _=>j.isLt) (fun j _=>good j)
    (fun v hv=>order_set raw ▸ List.mem_toFinset.mpr hv) (order_nodup raw)
    (tape_with_eof_modes id a.schedule G.records _ _ (mode_calendar ..) q hq xs) ⟨[],by simp⟩ path
  refine ⟨f,ef,fun j=>?_⟩
  have size:=state.sizes j
  rw [show (offeredRows ops).toFinset=G.records from order_set raw,sdiff_self] at size
  exact card_image_le.trans (by simpa [slotRecords,slotEdges] using size)

end MatchingPTAS.CausalCall
