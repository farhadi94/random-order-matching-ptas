import MatchingPTAS.CausalTerminalFields

/-! A surviving master execution yields exactly its physical frame with
the true original rows. Every intermediate guarded update preserves the
guard invariant, including the update on the last original edge. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset PrefixOrders UnknownLength
open scoped Classical
variable {n k cap b m D : ℕ}

theorem guarded_path (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (ops : List (Op (Window k) (Record n)))
    (h z : FullHistory n k cap b) (ok : ∀f,h.current=some f → guard f=true)
    (path : z∈(ticketOps c guard D id tab ops h).support) : ∀f,z.current=some f → guard f=true := by
  induction ops generalizing h with
  | nil=>simp only [ticketOps,List.map_nil,fixedOps,PMF.mem_support_pure_iff] at path;subst z;exact ok
  | cons op ops ih=>
    cases op with
    | boundary w=>
      obtain ⟨mid,step,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp path
      apply ih mid _ tail
      intro f eq
      cases on : h.current with
      | none=>simp only [tracedOp,on,PMF.mem_support_pure_iff] at step;subst mid;contradiction
      | some s=>
        simp only [tracedOp,on] at step
        obtain ⟨v,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp step
        change (if guard v.2 then some v.2 else none)=some f at eq
        by_cases good : guard v.2 <;> simp_all
    | arrival w x=>
      obtain ⟨mid,step,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp path
      apply ih mid _ tail
      intro f eq
      cases on:h.current with
      | none=>simp only [ticketArrival,on,PMF.mem_support_pure_iff] at step;subst mid;contradiction
      | some s=>
        simp only [ticketArrival,on,PMF.mem_support_pure_iff] at step;subst mid
        let v:=applyPhysical c w s (promisedVotes c s D id tab x) x
        change (if guard v then some v else none)=some f at eq
        by_cases good : guard v <;> simp_all

theorem master_live_frame (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (D : ℕ) (id : Edge n↪Fin m) (G : GraphInput n) (ss : List (Window k×Request)) (obs : Extraction k b)
    (r : ℝ) (z : Master n k cap b m D) (reachable : z∈(masterLaw c colors shapeGuard ss G id D).support)
    (f : Frame n k cap b) (live : z.2.current=some f) :
    let u:=fullSample c obs G r z.2
    u.stopped=false ∧ u.finalFrame=f ∧ ∀j : Fin k,isStopped f.boxes[j.val]=false := by
  intro u
  obtain ⟨tab,_,start⟩:=(PMF.mem_support_bind_iff _ _ _).mp reachable
  obtain ⟨h,born,path⟩:=(PMF.mem_support_bind_iff _ _ _).mp start
  rw [initial_law] at born
  obtain ⟨χ,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp born
  obtain ⟨p,hp,xs,hxs,go⟩:=calendar_tail_witness c shapeGuard id tab ss (initialHistory χ,G.records) z path
  have guard:=guarded_path c shapeGuard id tab _ _ _ (by intro v hv;injection hv with eq;subst v;exact initial_shape χ) go f live
  have all:=full_offer_order id ss G.records p hp xs hxs
  have src:=prefix_labels c shapeGuard D id tab _ (fun x=>x∈G.records)
    (fun x hx=>order_set all ▸ List.mem_toFinset.mpr hx) (initialHistory χ) z.2
    (by intro v hv;injection hv with eq;subst v;intro j;simp [emptyFrame,Box.rows,fields]) go f live
  have orig : ∀x∈retained (bankOf f.boxes),x∈G.records:=by
    intro x hx;obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp hx
    exact (src j).1 x hj
  have each := of_decide_eq_true (p:=∀j : Fin k,scratchAlive f.scratch[j.val]=true ∧ isStopped f.boxes[j.val]=false) guard
  exact ⟨by simp only [u,fullSample,liftFrame,live,dif_pos orig],
    by simp only [u,fullSample,liftFrame,live,dif_pos orig],fun j=>(each j).2⟩

end MatchingPTAS.CausalCall
