import MatchingPTAS.CausalGuardedPrefix
import MatchingPTAS.CausalVoteCoordinate
import MatchingPTAS.CausalRemainingSchedule
import MatchingPTAS.CausalStampedContinuation

/-! At a physical freeze, every admitted future original label whose
stamped hash bit is true is returned by its own box. Its gate is
measurable from the older columns, before exposing this stamped hash. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength
open scoped Classical
variable {n k cap b m : ℕ}

def frozenGate (c : CopyCode n k cap b) (s : Frame n k cap b) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (j : Fin k) (x : Record n) :=
  c.candidate s.colors j (promisedVotes c s D id t x) x

theorem gate_only_prior (c : CopyCode n k cap b) (s : Frame n k cap b) (D : ℕ)
    (id : Edge n ↪ Fin m) (t u : Fin m→EdgeTicket k D) (j : Fin k) (x : Record n)
    (causal : readsEarlier (c.candidate s.colors)) (same : ∀e i,i.val<j.val→t e i=u e i) :
    frozenGate c s D id t j x=frozenGate c s D id u j x := by
  apply causal
  exact older_tickets_preserved D j.val (c.candidate s.colors) causal s.policies s.policies x
    (t (id x.edge)) (u (id x.edge)) (fun _ _=>rfl) (same _)

theorem accepted_suffix_boxes (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (t : Fin m→EdgeTicket k D) (s last : Frame n k cap b) (h out : FullHistory n k cap b)
    (beg : h.current=some s) (alive : out.current=some last) (liveBoxes : ∀j : Fin k,isStopped last.boxes[j.val]=false)
    (j : Fin k) (d : Departure n) (policy : s.policies[j.val]=some d)
    (causal : readsEarlier (c.candidate s.colors)) (ops : List (Op (Window k) (Record n)))
    (frozen : ∀op∈ops,preservesPrefix c (j.val+1) op)
    (can : out∈(fixedOps (tracedOp c guard) (ticketArrival c guard D) t (ops.map (keyOp id)) h).support) :
    let S:=((offeredRows ops).toFinset.filter (fun x=>frozenGate c s D id t j x))
    let hash:=fun (e : Edge n)=>t (id e) j (indexRule D d e)
    (edgeSet S).filter (fun e=>hash e)⊆edgeSet last.boxes[j.val].rows.toFinset := by
  intro S hash
  let f:=promisedVotes c s D id t
  have prior : samePrefix (j.val+1) s s.boxes h := by
    intro u eq;rw [beg] at eq;cases eq;exact ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩
  have eq:=((unchanged_prefix_slots c _ D (j.val+1) id t s causal ops frozen s.boxes h out prior can last alive).2 j
    (Nat.lt_succ_self _)).2
  have bounded : isStopped last.boxes[j.val]=false:=liveBoxes j
  intro e he
  obtain ⟨yes,bit⟩:=mem_filter.mp he
  obtain ⟨x,hx,rfl⟩:=mem_image.mp yes
  obtain ⟨unread,permit⟩:=mem_filter.mp hx
  have pass : (f x)[j.val]=true := by
    change (promisedVotes c s D id t x)[j.val]=true
    rw [show (promisedVotes c s D id t x)[j.val]= _ from own_ticket D (c.candidate s.colors) causal
       s.policies x (t (id x.edge)) j d policy]
    change (frozenGate c s D id t j x && takeField D s.policies x j (t (id x.edge) j))=true
    simp only [takeField,policy,permit,Bool.true_and]
    exact bit
  apply mem_image.mpr
  refine ⟨x,List.mem_toFinset.mpr ?_,rfl⟩
  rw [eq] at bounded ⊢
  exact (live_advanced_row s.boxes f (offeredRows ops) j bounded x).mpr (Or.inr ⟨List.mem_toFinset.mp unread,pass⟩)

theorem accepted_suffix (c : CopyCode n k cap b) (width D : ℕ) (id : Edge n ↪ Fin m)
    (t : Fin m→EdgeTicket k D) (s last : Frame n k cap b) (h out : FullHistory n k cap b)
    (beg : h.current=some s) (alive : out.current=some last) (allowed : frameGuard width last=true)
    (j : Fin k) (d : Departure n) (policy : s.policies[j.val]=some d)
    (causal : readsEarlier (c.candidate s.colors)) (ops : List (Op (Window k) (Record n)))
    (frozen : ∀op∈ops,preservesPrefix c (j.val+1) op)
    (can : out∈(fixedOps (tracedOp c (frameGuard width)) (ticketArrival c (frameGuard width) D) t (ops.map (keyOp id)) h).support) :
    let S:=((offeredRows ops).toFinset.filter (fun x=>frozenGate c s D id t j x))
    let hash:=fun (e : Edge n)=>t (id e) j (indexRule D d e)
    (edgeSet S).filter (fun e=>hash e)⊆edgeSet last.boxes[j.val].rows.toFinset := by
  exact accepted_suffix_boxes c (frameGuard width) D id t s last h out beg alive (fun j=>((of_decide_eq_true allowed) j).2.2.2) j d policy causal ops frozen can

end MatchingPTAS.CausalCall
