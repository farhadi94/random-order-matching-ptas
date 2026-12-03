import MatchingPTAS.CausalUnusedBox
import MatchingPTAS.CausalJournalCounts
import MatchingPTAS.CausalPriceSchedule

/-! An uninstalled slot stays empty even when other groups have already
frozen. In particular the outer marking-only slots remain empty at EOF. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset
open scoped Classical
variable {n k cap b m D : ℕ}

def dormant (j : Fin k) (h : FullHistory n k cap b) :=
  ∀f,h.current=some f→f.policies[j.val]=none ∧ f.boxes[j.val]=Box.live [] (by simp)

theorem dormant_start (colors : PMF (Vector (Finset (Fin n)) b)) (ok : Frame n k cap b→Bool)
    (j : Fin k) (h : FullHistory n k cap b) (on : h∈(tracedStart colors ok).support) : dormant j h:=by
  obtain ⟨χ,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp on
  intro f yes
  by_cases pass : ok (emptyFrame (k:=k) (cap:=cap) χ) <;> simp [pass] at yes
  subst f;simp [emptyFrame]

theorem dormant_ops (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (id : Edge n↪Fin m)
    (tab : Fin m→EdgeTicket k D) (causal : ∀χ,readsEarlier (c.candidate χ)) (j : Fin k)
    (ops : List (Op (Window k) (Record n))) (quiet : ∀w,.boundary w∈ops→freezer w≠some (c.group j))
    (h y : FullHistory n k cap b) (start : dormant j h)
    (go : y∈(fixedOps (tracedOp c ok) (ticketArrival c ok D) tab (ops.map (keyOp id)) h).support) : dormant j y:=by
  induction ops generalizing h with
  | nil=>simp [fixedOps] at go;subst y;exact start
  | cons op ops ih=>
    have nextQuiet (w) (hw) :=quiet w (List.mem_cons_of_mem op (show Op.boundary w∈ops from hw))
    cases op with
    | boundary w=>
      obtain ⟨v,step,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp go
      apply ih nextQuiet v _ tail
      intro f hf
      have proj : v.current∈(opStep (copyProgram c (PMF.pure h.colors) ok) (.boundary w) h.current).support:=by
        rw [←traced_op_project];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨v,step,rfl⟩
      rw [hf] at proj
      cases on : h.current with
      | none=>simp [on,opStep,copyProgram] at proj
      | some s=>
        rw [on] at proj
        obtain ⟨v,hv,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp proj
        by_cases pass : ok v <;> simp [pass] at eq
        subst v
        exact ⟨(other_policies c w s f hv j (quiet _ List.mem_cons_self)).trans (start s on).1,
          entry_unused c ok w j h v (fun y on=>(start y on).2) step f hf⟩
    | arrival w x=>
      obtain ⟨v,step,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp go
      apply ih nextQuiet v _ tail
      intro f hf
      cases on : h.current with
      | none=>simp [ticketArrival,on] at step;subst v;contradiction
      | some s=>
        let bits:=promisedVotes c s D id tab x
        let u:=applyPhysical c w s bits x
        have eq : v=recordEvent h (.arrival w x) [] (some bits) (if ok u then some u else none):=by
          simpa only [keyOp,ticketArrival,on,PMF.mem_support_pure_iff,bits,u,promisedVotes] using step
        subst v;change (if ok u then some u else none)=some f at hf
        by_cases pass : ok u <;> simp [pass] at hf
        subst f
        have known:=start s on
        have zero : bits[j.val]=false:=by
          rw [show bits[j.val]=_ from vote_coordinate (c.candidate s.colors) (causal s.colors) s.policies x _ j,
            known.1];rfl
        exact ⟨(congrArg (fun t : Vector _ k=>t[j.val]) (freeze_fields c w s bits x).2).trans known.1,
          by simp [u,physical_boxes,saveVotes,zero,known.2]⟩

theorem dormant_requests (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (id : Edge n↪Fin m)
    (tab : Fin m→EdgeTicket k D) (causal : ∀χ,readsEarlier (c.candidate χ)) (j : Fin k) (ws : List (Window k×Request))
    (quiet : c.group j∉(ws.map Prod.fst).filterMap freezer) (s y : Position n k cap b) (start : dormant j s.1)
    (go : y∈(physicalRequests c ok D id tab ws s).support) : dormant j y.1:=by
  rw [physicalRequests,prefix_ops_fixed] at go
  obtain ⟨r,can,fin⟩:=(PMF.mem_support_bind_iff _ _ _).mp go
  obtain ⟨v,hv,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp fin
  apply dormant_ops c ok id tab causal j r.1 _ s.1 v start (by simpa only [staticRun,PMF.pure_bind] using hv)
  intro w hw eq
  have inWs : w∈ws.map Prod.fst:=by rw [←prefix_controls id ws s.2 r can];exact List.mem_filterMap.mpr ⟨_,hw,rfl⟩
  exact quiet (List.mem_filterMap.mpr ⟨w,inWs,eq⟩)

theorem dormant_eof (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (id : Edge n↪Fin m)
    (tab : Fin m→EdgeTicket k D) (causal : ∀χ,readsEarlier (c.candidate χ)) (j : Fin k)
    (s : Position n k cap b) (z : Master n k cap b m D) (off : dormant j s.1)
    (done : z∈(finishMaster c ok D id tab s).support) : dormant j z.2:=by
  obtain ⟨xs,_,last⟩:=(PMF.mem_support_bind_iff _ _ _).mp done
  obtain ⟨u,hu,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp last
  apply dormant_ops c ok id tab causal j (xs.map (.arrival none)) _ s.1 u off (by simpa only [staticTail,staticRun,PMF.pure_bind] using hu)
  intro w hw;obtain ⟨x,_,eq⟩:=List.mem_map.mp hw;contradiction

end MatchingPTAS.CausalCall
