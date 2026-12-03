import MatchingPTAS.SamplingCapacityBoundary
import MatchingPTAS.SamplingCapacityPlan
import MatchingPTAS.SamplingTrainingBlocks

/-! An actual supported original-edge trace remains live whenever the
size certificates of its attained freezes pass. The hypotheses at a
freeze refer only to its live before/after frames on this same trace. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver UnknownLength
open scoped Classical
variable {n k cap b D m : ℕ}

def unreadStep (U : Finset (Record n)) : Op (Window k) (Record n)→Finset (Record n)
  | .boundary _=>U
  | .arrival _ x=>U.erase x

def liveBirth (c : CopyCode n k cap b) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (limit : Fin k→ℕ) (U : Finset (Record n)) (h z : FullHistory n k cap b) :
    Op (Window k) (Record n)→Prop
  | .boundary (.freeze g N)=>∀f term,h.current=some f→z.current=some term→
      (∀j : Fin k,g.val≤j.val→f.policies[j.val]=none) ∧ BirthSize c id tab limit U f (.freeze g N) term
  | _=>True

def attainedBirths (c : CopyCode n k cap b) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (limit : Fin k→ℕ) (U : Finset (Record n)) (h out : FullHistory n k cap b) :
    List (Op (Window k) (Record n))→Prop
  | []=>True
  | op::ops=>∀z,z∈(ticketOps c shapeGuard D id tab [op] h).support →
    out∈(ticketOps c shapeGuard D id tab ops z).support →
    liveBirth c id tab limit U h z op ∧ attainedBirths c id tab limit (unreadStep U op) z out ops

theorem guarded_storage (G : GraphInput n) (c : CopyCode n k cap b) (id : Edge n↪Fin m)
    (tab : Fin m→EdgeTicket k D) (limit : Fin k→ℕ) (U : Finset (Record n)) (h out : FullHistory n k cap b)
    (s : Frame n k cap b) (ops : List (Op (Window k) (Record n))) (phase : Fin k→PhaseMode)
    (causal : ∀χ,readsEarlier (c.candidate χ)) (ref : ∀g q y,c.ref g q y=beforeHit g.val q)
    (order : ∀j : Fin k,(c.group j).val≤j.val) (calendar : ∀g i,Op.boundary (.reference g i)∈ops→∃j : Fin k,c.group j=g)
    (capacity : ∀j,limit j<cap) (sparse : ReferenceFits G c limit)
    (source : ∀x∈offeredRows ops,x∈U) (once : (offeredRows ops).Nodup)
    (start : h.current=some s) (valid : ValidModes c s phase) (saved : GuardStore G c id tab limit U s)
    (modes : commandModes phase ops) (paid : attainedBirths c id tab limit U h out ops)
    (can : out∈(ticketOps c shapeGuard D id tab ops h).support) :
    ∃term,out.current=some term ∧ GuardStore G c id tab limit (U \ (offeredRows ops).toFinset) term := by
  induction ops generalizing U h phase s with
  | nil=>
    have eq : out=h:=by simpa only [ticketOps,List.map_nil,fixedOps,PMF.mem_support_pure_iff] using can
    exact ⟨s,eq ▸ start,by simpa [offeredRows] using saved⟩
  | cons op ops ih=>
    rw [show op::ops=[op]++ops from rfl,ops_append] at can
    obtain ⟨z,head,rest⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
    have reports:=paid z head rest
    have cal (g i) (inside : Op.boundary (.reference g i)∈ops):=calendar g i (List.mem_cons_of_mem _ inside)
    cases op with
    | boundary w=>
      have ent : z∈(tracedOp c shapeGuard (.boundary w) h).support:=by
        simpa only [ticketOps,List.map_cons,List.map_nil,keyOp,fixedOps,PMF.bind_pure] using head
      rw [tracedOp,start] at ent
      obtain ⟨⟨hits,f⟩,draw,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp ent
      have outcome : z.current=(if shapeGuard f then some f else none):=by rw [←eq];rfl
      let v:=promisedVotes c s D id tab
      have cover g i (atW : w=.reference g i) : (tagged s.boxes v g.val U).card≤cap:=by
        obtain ⟨j,grp⟩:=calendar g i (by simp [atW]);rw [←grp];exact (sparse s v U saved.bank saved.sizes j).le
      have room:=entry_buffer c s w hits f saved.buffers v U ref cover draw
      have entry : f∈(enterWindow c w s).support:=by rw [←traced_entry_project];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(hits,f),draw,rfl⟩
      have passes : shapeGuard f=true:=decide_eq_true (modes_shape c f _ (live_entry c w s f phase valid modes.1 entry room.1))
      have next : z.current=some f:=by rw [outcome,if_pos passes]
      have cold (g N) (atW : w=.freeze g N) (j : Fin k) (later : g.val≤j.val) : s.policies[j.val]=none:=by
        subst w;exact ((reports.1 s f start next).1 j later)
      have birth : shapeGuard f=true→BirthSize c id tab limit U s w f:=by
        intro _ g N eqw
        subst w;exact (reports.1 s f start next).2 g N rfl
      have step:=capacity_boundary G c id tab limit U s phase w hits f (causal s.colors) ref order
        (fun g i eqw=>calendar g i (by simp [eqw])) cold sparse valid saved modes.1 draw birth
      exact ih U z f (afterMode phase w) cal source once next step.1 step.2 modes.2 reports.2 rest
    | arrival w x=>
      let v:=promisedVotes c s D id tab
      let f:=applyPhysical c w s (v x) x
      have here : x∈U:=source x List.mem_cons_self
      have step:=capacity_arrival G c id tab limit U s phase w x here modes.1 ref capacity sparse valid saved
      have pass : shapeGuard f=true:=decide_eq_true (modes_shape c f phase step.1)
      have next : z.current=some f:=by
        have eq : z=recordEvent h (.arrival w x) [] (some (v x)) (if shapeGuard f then some f else none):=by
          simpa only [ticketOps,List.map_cons,List.map_nil,keyOp,fixedOps,PMF.bind_pure,ticketArrival,start,PMF.mem_support_pure_iff,f,v,promisedVotes] using head
        rw [eq];change (if shapeGuard f then some f else none)=_;rw [if_pos pass]
      have simple:=List.nodup_cons.mp once
      have remain (y) (hy : y∈offeredRows ops) : y∈U.erase x:=mem_erase.mpr ⟨fun eq=>simple.1 (eq ▸ hy),source y (List.mem_cons_of_mem _ hy)⟩
      obtain ⟨term,ended,storage⟩:=ih (U.erase x) z f phase cal remain simple.2 next step.1 step.2 modes.2 reports.2 rest
      have endset : (U.erase x)\(offeredRows ops).toFinset=U\(offeredRows (.arrival w x::ops)).toFinset:=by
        ext y;simp [offeredRows];tauto
      exact ⟨term,ended,endset ▸ storage⟩

end MatchingPTAS.CausalCall
