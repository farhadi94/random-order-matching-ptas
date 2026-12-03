import MatchingPTAS.ResourceBank
import MatchingPTAS.SamplingDriver

/-! # A staged single-record controller for a sampling call

First-window records are retained in a bounded physical buffer. The next two
windows have no candidate-edge buffer. They immediately update the endpoint
arrays. At a boundary, the outgoing mode's temporary storage is dropped.
-/
namespace MatchingPTAS.Resources
open SamplingDriver
variable {n cap : ℕ}

def liveSet (s : State n) (i : ℕ) := Finset.univ.filter (fun v : Fin n => s.stamp[v.val]=i)

def updateQ (T : Finset (Fin n)) (w : Fin n→ℚ) (load : Vector ℚ n) (e : Edge n) : Vector ℚ n :=
  if e.lo∈T ∧ e.hi∈T then
    (load.set e.lo.val (load[e.lo.val]+w e.hi)).set e.hi.val (load[e.hi.val]+w e.lo)
  else load

theorem updateQ_eq (T : Finset (Fin n)) (w : Fin n→ℚ) (load : Vector ℚ n) (e : Edge n) :
    updateQ T w load e=SamplingDriver.update T w load e := rfl

/-- Each stage owns at most one set of per-vertex arrays and a capped
reference buffer. The list in a reference slot consists only of physical
records, including stored reference records replayed before the window. -/
inductive WorkSlot (n cap : ℕ) where
  | reference (prior : State n) (markers : Box (Record n) cap)
  | candidates (prior : State n) (T : Finset (Fin n)) (weights balances : Vector ℚ n)
  | degrees (prior : State n) (T : Finset (Fin n)) (balances count : Vector ℚ n)
  | frozen (prior : State n)
  | stopped

def freshMarkers (prior : State n) : WorkSlot n cap := .reference prior (.live [] (by simp))

/-- The phase changes exclusively at public quota boundaries. A recognition
bit in reference phase includes the original endpoint censor; on candidate
and degree phases it is the caller's selection on this same original label. -/
def onArrival (state : WorkSlot n cap) (recognized : Bool) (x : Record n) : WorkSlot n cap :=
  if !recognized then state else
  match state with
  | .reference prior b => .reference prior (b.offer x)
  | .candidates prior T w balances => .candidates prior T w (updateQ T (fun v=>w[v.val]) balances x.edge)
  | .degrees prior T balances count => .degrees prior T balances (updateQ T (fun _=>1) count x.edge)
  | .frozen prior => .frozen prior
  | .stopped => .stopped

/-- Build scores from the current temporary buffer only. The evaluator takes
the actual ordered list of retained reference records and returns one value
per root, already multiplied by the prescribed stage increment. -/
def openCandidates (i : ℕ) (score : List (Record n)→Fin n→ℚ) : WorkSlot n cap→WorkSlot n cap
  | .reference prior (.live xs _) => .candidates prior (liveSet prior i) (Vector.ofFn (score xs)) prior.total
  | _ => .stopped

def openDegrees : WorkSlot n cap→WorkSlot n cap
  | .candidates prior T _ balances =>
    .degrees prior (T.filter (fun v=>balances[v.val]<1)) balances (Vector.replicate n 0)
  | _ => .stopped

def completeStage (i : ℕ) (limit : ℚ) : WorkSlot n cap→WorkSlot n cap
  | .degrees prior T balances count =>
    let keep := T.filter (fun v=>count[v.val]≤limit)
    .frozen ⟨balances,Vector.ofFn (fun v=>if v∈keep then i+1 else prior.stamp[v.val]),
      Vector.ofFn (fun v=>if v∈liveSet prior i then decide (1≤balances[v.val]) else prior.byLoad[v.val])⟩
  | _ => .stopped

def readPhase (yes : Record n→Bool) (xs : List (Record n)) (s : WorkSlot n cap) :=
  xs.foldl (fun s x=>onArrival s (yes x) x) s

theorem reference_fold (yes : Record n→Bool) (xs : List (Record n)) (s : State n) (b : Box (Record n) cap) :
    readPhase yes xs (.reference s b) = .reference s ((xs.filter yes).foldl Box.offer b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change readPhase yes xs (onArrival _ (yes x) x) = _
    by_cases h : yes x=true
    · rw [List.filter_cons_of_pos h,List.foldl_cons]
      simpa only [onArrival,h,Bool.not_true,Bool.false_eq_true,if_false] using ih (b.offer x)
    · rw [List.filter_cons_of_neg h]
      simpa only [onArrival,Bool.eq_false_iff.mpr h,Bool.not_false,if_true] using ih b

theorem candidates_fold (yes : Record n→Bool) (xs : List (Record n)) (s : State n) (T : Finset (Fin n))
    (weights balances : Vector ℚ n) :
    readPhase yes xs (.candidates s T weights balances : WorkSlot n cap) =
      .candidates s T weights (((xs.filter yes).map Record.edge).foldl
        (SamplingDriver.update T (fun v=>weights[v.val])) balances) := by
  induction xs generalizing balances with
  | nil => rfl
  | cons x xs ih =>
    change readPhase yes xs (onArrival _ (yes x) x)=_
    by_cases h : yes x=true
    · rw [List.filter_cons_of_pos h,List.map_cons,List.foldl_cons]
      simpa only [onArrival,h,Bool.not_true,Bool.false_eq_true,if_false,updateQ_eq] using
        ih (SamplingDriver.update T (fun v=>weights[v.val]) balances x.edge)
    · rw [List.filter_cons_of_neg h]
      simpa only [onArrival,Bool.eq_false_iff.mpr h,Bool.not_false,if_true] using ih balances

theorem degrees_fold (yes : Record n→Bool) (xs : List (Record n)) (s : State n) (T : Finset (Fin n))
    (balances count : Vector ℚ n) :
    readPhase yes xs (.degrees s T balances count : WorkSlot n cap) =
      .degrees s T balances (((xs.filter yes).map Record.edge).foldl (SamplingDriver.update T (fun _=>1)) count) := by
  induction xs generalizing count with
  | nil => rfl
  | cons x xs ih =>
    change readPhase yes xs (onArrival _ (yes x) x)=_
    by_cases h : yes x=true
    · rw [List.filter_cons_of_pos h,List.map_cons,List.foldl_cons]
      simpa only [onArrival,h,Bool.not_true,Bool.false_eq_true,if_false,updateQ_eq] using
        ih (SamplingDriver.update T (fun _=>1) count x.edge)
    · rw [List.filter_cons_of_neg h]
      simpa only [onArrival,Bool.eq_false_iff.mpr h,Bool.not_false,if_true] using ih count

/-- The materialized label-by-label stage performs exactly the two folds of
SamplingDriver.step. Old records (in replay) and first-window arrivals (in h)
enter the same physical buffer; dense observations j,d enter only the folds.
Recognition functions are arbitrary fixed functions on the realized records. -/
theorem physical_stage (cfg : Config n) (i : ℕ) (s : State n)
    (replay h j d : List (Record n)) (mark cand trim : Record n→Bool)
    (score : List (Record n)→Fin n→ℚ)
    (space : (h.filter mark).length+replay.length≤cap)
    (score_ok : ∀v,
      score ((h.filter mark).reverse++replay) v =
      cfg.size i*refEstimate cfg i (((h.filter mark).reverse++replay).map Record.edge).toFinset v) :
    let b : Batch n := ⟨(((h.filter mark).reverse++replay).map Record.edge).toFinset,
      (j.filter cand).map Record.edge,(d.filter trim).map Record.edge⟩
    let r := readPhase mark h (.reference s (.live replay (by omega)) : WorkSlot n cap)
    let c := readPhase cand j (openCandidates i score r)
    let g := readPhase trim d (openDegrees c)
    completeStage i (cfg.degreeLimit i) g=.frozen (SamplingDriver.step cfg i s b) := by
  dsimp only
  rw [reference_fold,Box.fullBuffer cap (h.filter mark) replay (by omega)]
  simp only [openCandidates,candidates_fold,openDegrees,degrees_fold,completeStage,SamplingDriver.step,
    keepActive,postLoad,SamplingDriver.balances,liveSet,active,Vector.getElem_ofFn]
  simp_rw [score_ok]
  rfl

end MatchingPTAS.Resources
