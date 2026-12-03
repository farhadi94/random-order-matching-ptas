import MatchingPTAS.CausalDatedWitness
import MatchingPTAS.CausalEmptyWindow
import MatchingPTAS.SamplingTrainingBlocks

/-! Recover the actual price-stage frame for a specified digit tape,
including the exact, jointly sampled reference replay and the close action. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources SamplingDriver Finset
open scoped Classical
variable {n k cap b m : ℕ}

private theorem after_rows (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n↪Fin m) (t : Fin m→EdgeTicket k D) (w : Window k) (xs : List (Record n))
    (h out : FullHistory n k cap b) (can : out∈(followingRows c guard D id t w h xs).support) :
    out∈(ticketOps c guard D id t (xs.map (.arrival (some w))) h).support := by
  simpa only [followingRows,staticRun,PMF.pure_bind] using can

private theorem after_cell (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n↪Fin m) (t : Fin m→EdgeTicket k D) (w : Window k) (xs : List (Record n))
    (h out : FullHistory n k cap b) (can : out∈(staticCell c guard D id t w (PMF.pure h) xs).support) :
    out∈(ticketOps c guard D id t (cellOps w xs) h).support := by
  simpa only [staticCell,staticRun,cellOps,PMF.pure_bind] using can

theorem dated_stage_frame (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (j : Fin k) (i : ℕ)
    (s v u : Position n k cap b) (d : StageDates (Record n)) (f : Frame n k cap b)
    (on : s.1.current=some f) (seen : SeenStage c guard D id tab (c.group j) i s v d)
    (close : u∈(physicalRequests c guard D id tab [(.close (c.group j) i,.boundary)] v).support)
    (alive : u.1.current≠none) :
    let rows : StageRecords n:=⟨d.replay,seen.first,seen.second,seen.third⟩
    let v0:=promisedVotes c f D id tab
    let entry:=chosenBoundary c f d.replay (.reference (c.group j) i)
    u.1.current=some (rows.read c j i f v0) ∧ u.2=d.rest ∧
      guard (frameRows c (.reference (c.group j) i) v0 seen.first entry)=true := by
  intro rows vote ref
  let g:=c.group j
  have ctl:=control_witness c guard D id tab (.close g i) v u close
  have endOp : u.1∈(ticketOps c guard D id tab (cellOps (.close g i) []) v.1).support := by
    simpa only [ticketOps,cellOps,List.map_nil,List.map_cons,keyOp,fixedOps,PMF.bind_pure] using ctl.2
  have degreeOp:=after_cell c guard D id tab (.degrees g i) seen.third seen.secondEnd v.1 seen.visitDegree
  have candOp:=after_cell c guard D id tab (.candidates g i) seen.second seen.firstEnd seen.secondEnd seen.visitCandidate
  have firstOp:=after_rows c guard D id tab (.reference g i) seen.first _ _ seen.visitReference
  have degreeOn : v.1.current≠none:=fun off=>alive (stopped_persists c guard D id tab _ _ _ off endOp)
  have candOn : seen.secondEnd.current≠none:=fun off=>degreeOn (stopped_persists c guard D id tab _ _ _ off degreeOp)
  have firstOn : seen.firstEnd.current≠none:=fun off=>candOn (stopped_persists c guard D id tab _ _ _ off candOp)
  let hi:=startRef c guard g i s.1 d.replay
  have entered : hi.current≠none:=fun off=>firstOn (stopped_persists c guard D id tab _ _ _ off firstOp)
  have eqE : hi.current=(if guard ref then some ref else none):=by simp only [hi,startRef,on,boundaryFrame,recordEvent];rfl
  have allow : guard ref=true:=by by_contra no;exact entered (by rw [eqE];simp [no])
  have entryOn : hi.current=some ref:=by rw [eqE,if_pos allow]
  have ex:=live_arrivals c guard D id tab (.reference g i) seen.first ref hi seen.firstEnd entryOn firstOp firstOn
  let a:=frameRows c (.reference g i) vote seen.first ref
  have aOn : seen.firstEnd.current=some a:=by rw [ex];exact liveRead_final c _ _ _ _ _ entryOn
  have apass : guard a=true := by
    by_cases empty : seen.first=[]
    · simpa only [a,empty,frameRows,List.foldl_nil] using allow
    · exact checked_nonempty c guard D id tab _ hi seen.firstEnd a (by simpa using empty) firstOp aOn
  have A:=read_arrays .reference c j i vote seen.first ref
  let cand:=chosenBoundary c a [] (.candidates g i)
  obtain ⟨_,_,bEq⟩:=live_cell c guard D id tab (.candidates g i) seen.second a seen.firstEnd seen.secondEnd aOn candOp candOn
  let b':=frameRows c (.candidates g i) vote seen.second cand
  have va : promisedVotes c cand D id tab=vote:=by
    unfold vote promisedVotes;rw [show cand.colors=f.colors from A.1,show cand.policies=f.policies from A.2.1]
  have bOn : seen.secondEnd.current=some b' := by
    rw [bEq]
    exact (liveRead_final c _ _ _ _ _ rfl).trans (congrArg some (congrArg (fun v'=>frameRows c (.candidates g i) v' seen.second cand) va))
  have B:=read_arrays .candidates c j i vote seen.second cand
  let deg:=chosenBoundary c b' [] (.degrees g i)
  obtain ⟨_,_,dEq⟩:=live_cell c guard D id tab (.degrees g i) seen.third b' seen.secondEnd v.1 bOn degreeOp degreeOn
  let last:=frameRows c (.degrees g i) vote seen.third deg
  have vb : promisedVotes c deg D id tab=vote:=by
    unfold vote promisedVotes;rw [show deg.colors=f.colors from B.1.trans A.1,show deg.policies=f.policies from B.2.1.trans A.2.1]
  have lastOn : v.1.current=some last:=by
    rw [dEq]
    exact (liveRead_final c _ _ _ _ _ rfl).trans (congrArg some (congrArg (fun v'=>frameRows c (.degrees g i) v' seen.third deg) vb))
  obtain ⟨_,_,done⟩:=live_cell c guard D id tab (.close g i) [] last v.1 u.1 lastOn endOp alive
  exact ⟨congrArg FullHistory.current done,ctl.1.trans seen.unread,apass⟩

end MatchingPTAS.CausalCall
