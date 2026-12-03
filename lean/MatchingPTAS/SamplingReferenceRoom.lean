import MatchingPTAS.SamplingLiveWindow
import MatchingPTAS.ResourceGuardLaw

/-! A live physical reference window certifies both the exact temporary
buffer length and the space required by every previously frozen box. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver
open scoped Classical
variable {n k cap b m : ℕ}

private theorem checked_one (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (op : Op (Window k) (Record n))
    (h out : FullHistory n k cap b) (v : Frame n k cap b)
    (can : out∈(ticketOps c ok D id t [op] h).support) (on : out.current=some v) : ok v=true := by
  cases op with
  | boundary w=>
    simp only [ticketOps,List.map_cons,List.map_nil,keyOp,fixedOps,PMF.bind_pure] at can
    cases bef : h.current with
    | none=>simp [tracedOp,bef] at can;subst out;simp [recordEvent] at on
    | some f=>
      rw [tracedOp,bef] at can
      obtain ⟨⟨xs,bound⟩,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp can
      change (if ok bound then some bound else none)=some v at on
      by_cases yes : ok bound=true <;> simp [yes] at on
      exact on ▸ yes
  | arrival w x=>
    simp only [ticketOps,List.map_cons,List.map_nil,keyOp,fixedOps,PMF.bind_pure] at can
    cases bef : h.current with
    | none=>simp [ticketArrival,bef] at can;subst out;simp [recordEvent] at on
    | some f=>
      simp only [ticketArrival,bef,PMF.mem_support_pure_iff] at can
      subst out
      let v':=applyPhysical c w f (promisedVotes c f D id t x) x
      change (if ok v' then some v' else none)=some v at on
      by_cases yes : ok v'=true <;> simp [yes] at on
      exact on ▸ yes

theorem checked_nonempty (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n↪Fin m) (t : Fin m→EdgeTicket k D) (ops : List (Op (Window k) (Record n)))
    (h out : FullHistory n k cap b) (v : Frame n k cap b) (nonempty : ops≠[])
    (can : out∈(ticketOps c ok D id t ops h).support) (on : out.current=some v) : ok v=true := by
  induction ops generalizing h with
  | nil=>contradiction
  | cons op ops ih=>
    by_cases empty : ops=[]
    · subst ops;exact checked_one c ok D id t op h out v can on
    · cases op with
      | boundary w | arrival w x=>
        obtain ⟨mid,_,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
        exact ih mid empty tail

private theorem live_box_input {A : Type*} (xs : List A) (b : Box A cap)
    (alive : isStopped (xs.foldl Box.offer b)=false) :
    ∃old h,b=Box.live old h ∧ old.length+xs.length≤cap := by
  induction xs generalizing b with
  | nil=>cases b with
    | stopped=>contradiction
    | live old small=>exact ⟨old,small,rfl,by simpa using small⟩
  | cons x xs ih=>
    obtain ⟨next,hnext,eq,len⟩:=ih (b.offer x) alive
    cases b with
    | stopped=>contradiction
    | live old small=>
      by_cases room : old.length<cap
      · simp [Box.offer,room] at eq
        subst next
        exact ⟨old,small,rfl,by simp at len ⊢;omega⟩
      · simp [Box.offer,room] at eq

theorem original_boxes_fit (B : Vector (Box (Record n) cap) k) (v : Record n→Vector Bool k) (xs : List (Record n))
    (alive : ∀l : Fin k,isStopped (advance B v xs)[l.val]=false) : fits (votesOf v) (bankOf B) xs := by
  intro l
  have live:=alive l
  have eq : (advance B v xs)[l.val]=(xs.filter (votesOf v l)).foldl Box.offer (bankOf B l) := by
    change bankOf (advance B v xs) l=_
    rw [advance_as_bank,frozen_box]
  rw [eq] at live
  exact live_box_input _ _ live

private theorem read_stopped (xs : List (Record n)) (q : Record n→Bool) :
    readPhase q xs (.stopped : WorkSlot n cap)=.stopped := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases value : q x <;> simpa [readPhase,onArrival,List.foldl_cons,value] using ih

theorem replay_room (xs replay : List (Record n)) (q : Record n→Bool) (s : WorkSlot n cap)
    (h : scratchAlive (readPhase q xs (replaySlot s replay))=true) :
    (xs.filter q).length+replay.length≤cap := by
  cases s with
  | reference _ _ | candidates _ _ _ _ | degrees _ _ _ _ | stopped=>
    simp [replaySlot,read_stopped,scratchAlive] at h
  | frozen prior=>
    by_cases room : replay.length≤cap
    · simp only [replaySlot,room,dif_pos,reference_fold,scratchAlive,Bool.not_eq_true'] at h
      obtain ⟨old,_,eq,bound⟩:=live_box_input (xs.filter q) (.live replay room) h
      cases eq;omega
    · simp [replaySlot,room,read_stopped,scratchAlive] at h

theorem shape_reference_space (c : CopyCode n k cap b) (j : Fin k) (i : ℕ)
    (f : Frame n k cap b) (r xs : List (Record n)) (v : Record n→Vector Bool k)
    (ok : shapeGuard (frameRows c (.reference (c.group j) i) v xs
      (chosenBoundary c f r (.reference (c.group j) i)))=true) :
    (xs.filter (ReadKind.reference.recognizes c j f v)).length+r.length≤cap ∧
    fits (votesOf v) (bankOf f.boxes) xs := by
  let entered:=chosenBoundary c f r (.reference (c.group j) i)
  let a:=frameRows c (.reference (c.group j) i) v xs entered
  have fields:=read_arrays .reference c j i v xs entered
  have good := of_decide_eq_true (p:=∀j' : Fin k, scratchAlive a.scratch[j'.val]=true ∧ isStopped a.boxes[j'.val]=false) ok
  constructor
  · have work := (good j).1
    have input : entered.scratch[j.val]=replaySlot f.scratch[j.val] r := by simp [entered,chosenBoundary]
    have arr : a.scratch[j.val]=readPhase (ReadKind.reference.recognizes c j f v) xs (replaySlot f.scratch[j.val] r) :=
      fields.2.2.2.2.trans (by rw [input];rfl)
    rw [arr] at work
    exact replay_room xs r _ _ work
  · apply original_boxes_fit
    have boxes : a.boxes=advance f.boxes v xs:=fields.2.2.2.1
    rw [←boxes]
    exact fun l=>(good l).2

theorem numeric_guard_shape (width : ℕ) (f : Frame n k cap b) (accepted : frameGuard width f=true) : shapeGuard f=true := by
  unfold frameGuard at accepted
  unfold shapeGuard
  apply decide_eq_true
  exact fun j=>((of_decide_eq_true accepted) j).2.2

theorem actual_reference_space (c : CopyCode n k cap b) (width : ℕ) (j : Fin k) (i : ℕ)
    (f : Frame n k cap b) (r xs : List (Record n)) (v : Record n→Vector Bool k)
    (ok : frameGuard width (frameRows c (.reference (c.group j) i) v xs
      (chosenBoundary c f r (.reference (c.group j) i)))=true) :
    (xs.filter (ReadKind.reference.recognizes c j f v)).length+r.length≤cap ∧
    fits (votesOf v) (bankOf f.boxes) xs := by
  apply shape_reference_space c j i f r xs v
  exact numeric_guard_shape width _ ok

end MatchingPTAS.CausalCall
