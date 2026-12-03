import MatchingPTAS.CausalReplayWindow
import MatchingPTAS.CausalWindowKernel

/-! An actual marker or reference boundary uses the current same original
label date for replay and for the newly arriving prefix, with any later
continuation and all within-window ordering retained. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Concentration
open scoped Classical ENNReal
variable {n k cap b m : ℕ}

theorem keep_replay (q : ℚ) (old : List (Record n)) (U : Finset (Record n)) (id : Edge n ↪ Fin m)
    (simple : (old.map Record.edge).Nodup) (apart : ∀x∈old,∀y∈U,x.edge≠y.edge)
    {S : Type} (next : List (Record n)→Finset (Record n)→PMF S) :
    let μ:=independentFields (fun _ : Fin m=>Resources.coin q)
    let remaining:=markedSubset (fun (x : Record n)=>id x.edge) U
    μ.bind (fun z=>(replayCoins q old).bind (fun past=>next past (remaining z)))=
      μ.bind (fun z=>next (old.filter (fun x=>z (id x.edge))).reverse (remaining z)) := by
  intro μ remaining;apply PMF.ext;intro s
  apply (ENNReal.toReal_eq_toReal_iff' ((PMF.bind _ _).apply_ne_top s) ((PMF.bind _ _).apply_ne_top s)).mp
  rw [←PMF.toOuterMeasure_apply_singleton,←PMF.toOuterMeasure_apply_singleton,finite_bind_event,finite_bind_event]
  change oneMean (independentFields _) _=oneMean (independentFields _) _
  rw [field_mean,field_mean]
  exact replay_and_arrivals {s} q old U id simple apart next

def boundaryFrame (_c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (h : FullHistory n k cap b)
    (w : Window k) (rows : List (Record n)) (after : Frame n k cap b) :=
  recordEvent h (.boundary w) rows none (if guard after then some after else none)

def fromMark (s : Frame n k cap b) (g : Fin k) (rows : List (Record n)) :=
  {s with censors:=s.censors.set g.val (killedBy rows)}

def fromReference (c : CopyCode n k cap b) (s : Frame n k cap b) (g : Fin k) (rows : List (Record n)) :=
  {s with scratch:=groupMap c g s.scratch (fun _ prior=>replaySlot prior rows)}

theorem mark_action (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (g : Fin k)
    (h : FullHistory n k cap b) (s : Frame n k cap b) (alive : h.current=some s) :
    tracedOp c guard (.boundary (.mark g)) h=
      (replayCoins (c.originalRate g) (visible c s g)).map
        (fun rows=>boundaryFrame c guard h (.mark g) rows (fromMark s g rows)) := by
  simp [tracedOp,alive,tracedEntry,PMF.map_comp,Function.comp_def,boundaryFrame,fromMark]
  rfl

theorem reference_action (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (g : Fin k) (i : ℕ)
    (h : FullHistory n k cap b) (s : Frame n k cap b) (alive : h.current=some s) :
    tracedOp c guard (.boundary (.reference g i)) h=
      (replayCoins (c.referenceRate g i) ((visible c s g).filter (surviving s.censors[g.val]))).map
        (fun rows=>boundaryFrame c guard h (.reference g i) rows (fromReference c s g rows)) := by
  simp [tracedOp,alive,tracedEntry,PMF.map_comp,Function.comp_def,boundaryFrame,fromReference]
  rfl

def followingRows (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (t : Fin m→EdgeTicket k D) (w : Window k) (h : FullHistory n k cap b) (xs : List (Record n)) :=
  fixedOps (tracedOp c guard) (ticketArrival c guard D) t ((xs.map (.arrival (some w))).map (keyOp id)) h

theorem shared_window {T : Type} (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (w : Window k) (q : ℚ)
    (h : FullHistory n k cap b) (old : List (Record n)) (U : Finset (Record n))
    (build : List (Record n)→FullHistory n k cap b)
    (atEntry : tracedOp c guard (.boundary w) h=(replayCoins q old).map build)
    (simple : (old.map Record.edge).Nodup) (apart : ∀x∈old,∀y∈U,x.edge≠y.edge)
    (future : FullHistory n k cap b→Finset (Record n)→PMF T) :
    let μ:=independentFields (fun _ : Fin m=>Resources.coin q)
    let incoming:=markedSubset (fun (x : Record n)=>id x.edge) U
    μ.bind (fun z=>(orderKernel (incoming z)).bind (fun xs=>
      (staticCell c guard D id t w (PMF.pure h) xs).bind (fun endState=>future endState (U \ incoming z))))=
    μ.bind (fun z=>(orderKernel (incoming z)).bind (fun xs=>
      (followingRows c guard D id t w (build (old.filter (fun x=>z (id x.edge))).reverse) xs).bind
        (fun endState=>future endState (U \ incoming z)))) := by
  intro μ incoming
  let next (oldRows : List (Record n)) (part : Finset (Record n)) :=
    (orderKernel part).bind (fun xs=>(followingRows c guard D id t w (build oldRows) xs).bind
      (fun y=>future y (U \ part)))
  rw [←keep_replay q old U id simple apart next]
  congr 1;funext z
  unfold next
  change (orderKernel (incoming z)).bind _=(replayCoins q old).bind (fun past=>(orderKernel (incoming z)).bind _)
  rw [←PMF.bind_comm (orderKernel (incoming z)) (replayCoins q old) (fun xs past=>
    (followingRows c guard D id t w (build past) xs).bind (fun y=>future y (U \ incoming z)))]
  congr 1;funext xs
  simp only [staticCell,staticRun,PMF.pure_bind,List.map_cons,keyOp,fixedOps,atEntry,PMF.bind_map,PMF.bind_bind,Function.comp_def,followingRows]

end MatchingPTAS.CausalCall
