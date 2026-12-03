import MatchingPTAS.SamplingStageFrames
import MatchingPTAS.CausalFixedClocks

/-! Given a fixed ticket table, any supported live physical window is the
deterministic original-record fold with the replay carried by its boundary
event. This statement retains the entire event history. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver
open scoped Classical
variable {n k cap b m : ℕ}

abbrev ticketOps (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (ops : List (Op (Window k) (Record n))) :=
  fixedOps (tracedOp c ok) (ticketArrival c ok D) t (ops.map (keyOp id))

theorem stopped_persists (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (ops : List (Op (Window k) (Record n)))
    (h out : FullHistory n k cap b) (off : h.current=none) (can : out∈(ticketOps c ok D id t ops h).support) :
    out.current=none := by
  induction ops generalizing h with
  | nil=>
    have eq : out=h:=by simpa only [ticketOps,List.map_nil,fixedOps,PMF.mem_support_pure_iff] using can
    rw [eq];exact off
  | cons op ops ih=>
    cases op with
    | boundary w=>
      simp only [ticketOps,List.map_cons,keyOp,fixedOps,tracedOp,off,PMF.pure_bind] at can
      exact ih _ rfl can
    | arrival w x=>
      simp only [ticketOps,List.map_cons,keyOp,fixedOps,ticketArrival,off,PMF.pure_bind] at can
      exact ih _ rfl can

def liveRead (c : CopyCode n k cap b) (w : Window k) (vote : Record n→Vector Bool k) :
    List (Record n)→Frame n k cap b→FullHistory n k cap b→FullHistory n k cap b
  | [],_,h=>h
  | x::xs,f,h=>
    let next:=applyPhysical c (some w) f (vote x) x
    liveRead c w vote xs next (recordEvent h (.arrival (some w) x) [] (some (vote x)) (some next))

theorem liveRead_final (c : CopyCode n k cap b) (w : Window k) (v : Record n→Vector Bool k)
    (xs : List (Record n)) (f : Frame n k cap b) (h : FullHistory n k cap b) (on : h.current=some f) :
    (liveRead c w v xs f h).current=some (frameRows c w v xs f) := by
  induction xs generalizing f h with
  | nil=>exact on
  | cons x xs ih=>exact ih _ _ rfl

theorem live_arrivals (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (w : Window k) (xs : List (Record n))
    (f : Frame n k cap b) (h out : FullHistory n k cap b) (on : h.current=some f)
    (can : out∈(ticketOps c ok D id t (xs.map (.arrival (some w))) h).support) (alive : out.current≠none) :
    out=liveRead c w (promisedVotes c f D id t) xs f h := by
  induction xs generalizing f h with
  | nil=>simpa only [ticketOps,List.map_nil,fixedOps,liveRead,PMF.mem_support_pure_iff] using can
  | cons x xs ih=>
    let bits:=promisedVotes c f D id t
    let next:=applyPhysical c (some w) f (bits x) x
    let hist:=recordEvent h (.arrival (some w) x) [] (some (bits x)) (if ok next then some next else none)
    have tail : out∈(ticketOps c ok D id t (xs.map (.arrival (some w))) hist).support := by
      simpa only [hist,next,bits,promisedVotes,ticketOps,List.map_cons,keyOp,fixedOps,ticketArrival,on,PMF.pure_bind] using can
    by_cases good : ok next=true
    · have here : hist.current=some next := by simp [hist,recordEvent,good]
      have eq:=ih next hist here tail
      have stable:=freeze_fields c (some w) f (bits x) x
      have same : promisedVotes c next D id t=bits := by
        unfold bits promisedVotes;rw [show next.colors=f.colors from stable.1,show next.policies=f.policies from stable.2]
      rw [same] at eq
      simpa only [liveRead,hist,good,if_true] using eq
    · exact (alive (stopped_persists c ok D id t _ hist out (by simp [hist,recordEvent,good]) tail)).elim

def liveCell (c : CopyCode n k cap b) (D : ℕ) (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D)
    (w : Window k) (xs replay : List (Record n)) (f : Frame n k cap b) (h : FullHistory n k cap b) :=
  let entered:=chosenBoundary c f replay w
  liveRead c w (promisedVotes c entered D id t) xs entered (recordEvent h (.boundary w) replay none (some entered))

theorem live_cell (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (w : Window k) (xs : List (Record n))
    (f : Frame n k cap b) (h out : FullHistory n k cap b) (on : h.current=some f)
    (can : out∈(ticketOps c ok D id t (.boundary w::xs.map (.arrival (some w))) h).support)
    (alive : out.current≠none) :
    ∃hits,(hits,chosenBoundary c f hits w)∈(tracedEntry c w f).support ∧
      out=liveCell c D id t w xs hits f h := by
  obtain ⟨start,beg,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
  rw [tracedOp,on] at beg
  obtain ⟨⟨hits,entry⟩,possible,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp beg
  have chosen:=chosen_boundary c f w (hits,entry) possible
  change entry=chosenBoundary c f hits w at chosen;subst entry
  let new:=chosenBoundary c f hits w
  by_cases good : ok new=true
  · refine ⟨hits,possible,?_⟩
    have good' : ok (chosenBoundary c f hits w)=true:=good
    simp only [good',if_true] at tail
    exact live_arrivals c ok D id t w xs new _ out rfl tail alive
  · exact (alive (stopped_persists c ok D id t (xs.map (.arrival (some w))) _ out
      (by simp [recordEvent,show ok (chosenBoundary c f hits w)≠true from good]) tail)).elim

end MatchingPTAS.CausalCall
