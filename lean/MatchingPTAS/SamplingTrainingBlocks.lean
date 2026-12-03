import MatchingPTAS.CausalBoundaryFields
import MatchingPTAS.SamplingReferenceRoom
import MatchingPTAS.SamplingFrozenTrajectory

/-! Recovering the training records, with their actual replay events,
from a supported block schedule on an immutable table of tickets. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver
open scoped Classical
variable {n k cap b m : ℕ}

theorem ops_append (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (a b : List (Op (Window k) (Record n)))
    (h : FullHistory n k cap _) :
    ticketOps c ok D id t (a++b) h=(ticketOps c ok D id t a h).bind (ticketOps c ok D id t b) := by
  simpa only [staticRun,PMF.pure_bind] using static_append c ok D id t a b (PMF.pure h)

private theorem one_grows (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (op : Op (Window k) (Record n))
    (h h' : FullHistory n k cap b) (can : h'∈(ticketOps c ok D id t [op] h).support) :
    ∀ev∈h.reverseEvents,ev∈h'.reverseEvents := by
  cases op with
  | boundary w=>
    simp only [ticketOps,List.map_cons,List.map_nil,keyOp,fixedOps,PMF.bind_pure] at can
    cases bef : h.current with
    | none=>simp [tracedOp,bef] at can;subst h';exact fun _ hx=>List.mem_cons_of_mem _ hx
    | some f=>
      rw [tracedOp,bef] at can
      obtain ⟨pair,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp can
      exact fun _ hx=>List.mem_cons_of_mem _ hx
  | arrival w x=>
    simp only [ticketOps,List.map_cons,List.map_nil,keyOp,fixedOps,PMF.bind_pure] at can
    cases bef : h.current <;> simp only [ticketArrival,bef,PMF.mem_support_pure_iff] at can <;> subst h' <;>
      exact fun _ hx=>List.mem_cons_of_mem _ hx

theorem trace_grows (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (ops : List (Op (Window k) (Record n)))
    (h out : FullHistory n k cap b) (can : out∈(ticketOps c ok D id t ops h).support) :
    ∀ev∈h.reverseEvents,ev∈out.reverseEvents := by
  induction ops generalizing h with
  | nil=>
    have eq : out=h:=by simpa only [ticketOps,List.map_nil,fixedOps,PMF.mem_support_pure_iff] using can
    subst out;exact fun _ e=>e
  | cons op ops ih=>
    rw [show op::ops=[op]++ops from rfl,ops_append] at can
    obtain ⟨mid,beg,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
    exact fun ev e=>ih mid tail ev (one_grows c ok D id t op h mid beg ev e)

def replaySeen (w : Window k) (xs : List (Record n)) (h : FullHistory n k cap b) : Prop :=
  ∃ev∈h.reverseEvents,ev.step=.boundary w ∧ ev.replay=xs

private theorem liveRead_grows (c : CopyCode n k cap b) (w : Window k) (vote : Record n→Vector Bool k)
    (xs : List (Record n)) (f : Frame n k cap b) (h : FullHistory n k cap b) :
    ∀ev∈h.reverseEvents,ev∈(liveRead c w vote xs f h).reverseEvents := by
  induction xs generalizing f h with
  | nil=>exact fun _ e=>e
  | cons x xs ih=>exact fun ev e=>ih _ _ ev (List.mem_cons_of_mem _ e)

theorem peel_cell_checked (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (w : Window k) (xs : List (Record n))
    (rest : List (Op (Window k) (Record n))) (f : Frame n k cap b) (h out : FullHistory n k cap b)
    (on : h.current=some f) (can : out∈(ticketOps c ok D id t (cellOps w xs++rest) h).support)
    (alive : out.current≠none) :
    ∃(hits : List (Record n)) (mid : FullHistory n k cap b),
      (hits,chosenBoundary c f hits w)∈(tracedEntry c w f).support ∧ replaySeen w hits out ∧
      mid.current=some (frameRows c w (promisedVotes c (chosenBoundary c f hits w) D id t) xs (chosenBoundary c f hits w)) ∧
      ok (frameRows c w (promisedVotes c (chosenBoundary c f hits w) D id t) xs (chosenBoundary c f hits w))=true ∧
      out∈(ticketOps c ok D id t rest mid).support := by
  rw [ops_append] at can
  obtain ⟨mid,beg,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
  have good : mid.current≠none:=fun off=>alive (stopped_persists c ok D id t rest mid out off tail)
  obtain ⟨hits,entry,eq⟩:=live_cell c ok D id t w xs f h mid on beg good
  subst mid
  let new:=chosenBoundary c f hits w
  let ev : PhysicalEvent n k cap b:=⟨.boundary w,hits,none,h.current,some new⟩
  have logged : ev∈(liveCell c D id t w xs hits f h).reverseEvents :=
    liveRead_grows c w _ xs new (recordEvent h (.boundary w) hits none (some new)) ev List.mem_cons_self
  have fr := liveRead_final c w (promisedVotes c new D id t) xs new (recordEvent h (.boundary w) hits none (some new)) rfl
  have pass := checked_nonempty c ok D id t (cellOps w xs) h _ _ (by simp [cellOps]) beg fr
  exact ⟨hits,_,entry,⟨ev,trace_grows c ok D id t rest _ out tail ev logged,rfl,rfl⟩,fr,pass,tail⟩

theorem peel_cell (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (w : Window k) (xs : List (Record n))
    (rest : List (Op (Window k) (Record n))) (f : Frame n k cap b) (h out : FullHistory n k cap b)
    (on : h.current=some f) (can : out∈(ticketOps c ok D id t (cellOps w xs++rest) h).support)
    (alive : out.current≠none) :
    ∃(hits : List (Record n)) (mid : FullHistory n k cap b),
      (hits,chosenBoundary c f hits w)∈(tracedEntry c w f).support ∧ replaySeen w hits out ∧
      mid.current=some (frameRows c w (promisedVotes c (chosenBoundary c f hits w) D id t) xs (chosenBoundary c f hits w)) ∧
      out∈(ticketOps c ok D id t rest mid).support := by
  obtain ⟨xs',mid,entered,seen,frame,_,rest'⟩:=peel_cell_checked c ok D id t w xs rest f h out on can alive
  exact ⟨xs',mid,entered,seen,frame,rest'⟩

structure StageWindows (n : ℕ) where
  first : List (Record n)
  second : List (Record n)
  third : List (Record n)

def StageWindows.fill (s : StageWindows n) (hits : List (Record n)) : StageRecords n :=
  ⟨hits,s.first,s.second,s.third⟩

def StageWindows.ops (s : StageWindows n) (g : Fin k) (i : ℕ) :=
  cellOps (.reference g i) s.first ++ (cellOps (.candidates g i) s.second ++
      (cellOps (.degrees g i) s.third ++ cellOps (.close g i) []))

theorem stage_from_ops_checked (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (s : StageWindows n) (j : Fin k) (i : ℕ)
    (f : Frame n k cap b) (h out : FullHistory n k cap b) (on : h.current=some f)
    (can : out∈(ticketOps c ok D id t (s.ops (c.group j) i) h).support) (alive : out.current≠none) :
    ∃hits,replaySeen (.reference (c.group j) i) hits out ∧
       (hits,chosenBoundary c f hits (.reference (c.group j) i))∈(tracedEntry c (.reference (c.group j) i) f).support ∧
       ok (frameRows c (.reference (c.group j) i) (promisedVotes c f D id t) s.first
           (chosenBoundary c f hits (.reference (c.group j) i)))=true ∧
       out.current=some ((s.fill hits).read c j i f (promisedVotes c f D id t)) := by
  let g:=c.group j
  let vote:=promisedVotes c f D id t
  obtain ⟨hits,h1,allowed,seen,one,pass,tail⟩:=peel_cell_checked c ok D id t (.reference g i) s.first _ f h out on can alive
  let ref:=chosenBoundary c f hits (.reference g i)
  let a:=frameRows c (.reference g i) vote s.first ref
  have first : h1.current=some a:=one
  have A:=read_arrays .reference c j i vote s.first ref
  obtain ⟨_,h2,_,_,two,tail'⟩:=peel_cell c ok D id t (.candidates g i) s.second _ a h1 out first tail alive
  let cand:=chosenBoundary c a [] (.candidates g i)
  let b':=frameRows c (.candidates g i) vote s.second cand
  have va : promisedVotes c a D id t=vote := by unfold vote promisedVotes;rw [show a.colors=f.colors from A.1,show a.policies=f.policies from A.2.1]
  change h2.current=some (frameRows c (.candidates g i) (promisedVotes c a D id t) s.second cand) at two
  rw [va] at two
  have B:=read_arrays .candidates c j i vote s.second cand
  obtain ⟨_,h3,_,_,three,tail''⟩:=peel_cell c ok D id t (.degrees g i) s.third _ b' h2 out two tail' alive
  let deg:=chosenBoundary c b' [] (.degrees g i)
  let d:=frameRows c (.degrees g i) vote s.third deg
  have vb : promisedVotes c b' D id t=vote := by
    unfold vote promisedVotes
    rw [show b'.colors=f.colors from B.1.trans A.1,show b'.policies=f.policies from B.2.1.trans A.2.1]
  change h3.current=some (frameRows c (.degrees g i) (promisedVotes c b' D id t) s.third deg) at three
  rw [vb] at three
  have final:=live_cell c ok D id t (.close g i) [] d h3 out three tail'' alive
  obtain ⟨_,_,eq⟩:=final
  refine ⟨hits,seen,allowed,pass,?_⟩
  rw [eq];rfl

theorem stage_from_ops (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (s : StageWindows n) (j : Fin k) (i : ℕ)
    (f : Frame n k cap b) (h out : FullHistory n k cap b) (on : h.current=some f)
    (can : out∈(ticketOps c ok D id t (s.ops (c.group j) i) h).support) (alive : out.current≠none) :
    ∃hits,replaySeen (.reference (c.group j) i) hits out ∧
       (hits,chosenBoundary c f hits (.reference (c.group j) i))∈(tracedEntry c (.reference (c.group j) i) f).support ∧
       out.current=some ((s.fill hits).read c j i f (promisedVotes c f D id t)) := by
  obtain ⟨xs,seen,beg,_,done⟩:=stage_from_ops_checked c ok D id t s j i f h out on can alive
  exact ⟨xs,seen,beg,done⟩

end MatchingPTAS.CausalCall
