import MatchingPTAS.SamplingCalendarAgreement

/-! All stages use one original-label tape, including the suffix after
the last update; the freeze operation reads precisely its departure times. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver Concentration ClockHistory UnknownLength PriceRound Acquisition
open scoped Classical
variable {n k cap b m : ℕ}

theorem calendar_cursor (X : TrainingTest n m) (G : GraphInput n) (c : CopyCode n k cap b) (j : Fin k)
    (guard : Frame n k cap b→Bool) (shape : ∀f,guard f=true→shapeGuard f=true) (D : ℕ)
    (tab : Fin m→EdgeTicket k D) (base : Frame n k cap b) (U : Finset (Record n)) (N l i : ℕ) (bound : i+l≤N)
    (t : X.Tape l i) (s out : Position n k cap b) (cur : Cursor n) :
    let v:=promisedVotes c base D X.code tab
    (∀bits x,c.ref (c.group j) bits x=beforeHit (c.group j).val bits) →
    X.reference=clear base.censors[(c.group j).val] (edgeSet (tagged base.boxes v (c.group j).val U)) →
    ExactCalendarScore X G c j v base U N → Aligned G c j v base U s cur →
    calendarPath X c guard D X.code tab (c.group j) l i t s out → out.1.current≠none →
    Aligned G c j v base U out (X.finalCursor l i cur t) := by
  intro v r H score ok path alive
  induction l generalizing i s cur with
  | zero=>exact path ▸ ok
  | succ l ih=>
    obtain ⟨w,z,t⟩:=t
    obtain ⟨mid,next,⟨seen⟩,close,tail⟩:=path
    have live:=calendar_live X c guard D X.code tab (c.group j) l (i+1) t next out tail alive
    have step:=dated_cursor X G c j guard shape D tab base U N i (by omega) s mid next cur w z r H score ok seen close live
    apply ih (i+1) (by omega) t next (X.successor i cur (fun e=>pairMark (w e)) (fun e=>degreeMark (z e))) <;> assumption

theorem calendar_departure (X : TrainingTest n m) (G : GraphInput n) (c : CopyCode n k cap b) (j : Fin k)
    (guard : Frame n k cap b→Bool) (shape : ∀f,guard f=true→shapeGuard f=true) (D : ℕ)
    (tab : Fin m→EdgeTicket k D) (base : Frame n k cap b) (U : Finset (Record n)) (N : ℕ)
    (d : X.Tape N 0) (s mid out : Position n k cap b) (xs : List (Edge n)) (term : Frame n k cap b) :
    let v:=promisedVotes c base D X.code tab
    let A:=tapeData X N d xs
    (∀bits x,c.ref (c.group j) bits x=beforeHit (c.group j).val bits) →
    X.reference=clear base.censors[(c.group j).val] (edgeSet (tagged base.boxes v (c.group j).val U)) →
    ExactCalendarScore X G c j v base U N → Aligned G c j v base U s ⟨initial n,xs⟩ →
    mid∈(givenTape X c guard D X.code tab (c.group j) N 0 d s).support →
    out∈(physicalRequests c guard D X.code tab [(.freeze (c.group j) N,.boundary)] mid).support →
    out.1.current=some term →
    term.policies[j.val]=some ⟨N,(run X.cfg (A.input N).training N).stamp⟩ ∧
      (A.input N).suffix.toFinset=edgeSet (out.2.filter (fun x=>c.candidate base.colors j (v x) x)) ∧
      term.colors=base.colors ∧ term.censors=base.censors ∧
      ∀h : Fin k,c.group h≠c.group j → term.policies[h.val]=base.policies[h.val] := by
  intro v A ref H score good tape freeze done
  let w:=Window.freeze (c.group j) N
  have ctrl:=control_witness c guard D X.code tab w mid out freeze
  have op : out.1∈(ticketOps c guard D X.code tab (cellOps w []) mid.1).support := by
    simpa only [ticketOps,cellOps,List.map_nil,List.map_cons,keyOp,fixedOps,PMF.bind_pure] using ctrl.2
  have live : mid.1.current≠none:=fun off=>by simpa [done] using stopped_persists c guard D X.code tab _ _ _ off op
  have result:=calendar_cursor X G c j guard shape D tab base U N N 0 (by omega) d s mid ⟨initial n,xs⟩
    ref H score good (tape_path X c guard D X.code tab (c.group j) N 0 d s mid tape) live
  rw [final_data] at result
  obtain ⟨fr,on,colors,censors,policies,arr,_⟩:=result.witness
  obtain ⟨hits,_,endEq⟩:=live_cell c guard D X.code tab w [] fr mid.1 out.1 on op (by simp [done])
  have terminal : term=chosenBoundary c fr hits w:=by
    apply Option.some.inj;rw [←done,endEq];rfl
  have state : (A.cur N).arrays=run X.cfg (A.input N).training N:=trace_state X.cfg X.reference xs X.code A.pair A.third N
  constructor
  · rw [terminal]
    simp [w,chosenBoundary,arr,frozenStatus]
    exact congrArg State.stamp state
  · refine ⟨?_,terminal ▸ colors,terminal ▸ censors,?_⟩
    · rw [ctrl.1];exact result.remaining
    · intro h ne;rw [terminal]
      simp [w,chosenBoundary,groupMap,ne,policies]

end MatchingPTAS.CausalCall
