import MatchingPTAS.ResourceFastMatching
import MatchingPTAS.ResourceFrozenRules
import MatchingPTAS.ResourcePhysicalStage
import MatchingPTAS.ResourceQuotaMachine

/-! # A known-length integer-weight copy on actual physical records

Several tests can belong to one group, sharing its original reference sample
and all three physical windows. Earlier frozen rules remain live during every
later window. The only random objects held between labels are the public
vertex coins, realized endpoint censors, rule stamps, pending block quotas,
the current arrays and the capped physical subgraphs.
-/
namespace MatchingPTAS.Resources
open SamplingDriver
variable {n k cap b : ℕ}

inductive Window (k : ℕ) where
  | mark (group : Fin k)
  | reference (group : Fin k) (stage : ℕ)
  | candidates (group : Fin k) (stage : ℕ)
  | degrees (group : Fin k) (stage : ℕ)
  | close (group : Fin k) (stage : ℕ)
  | freeze (group : Fin k) (stages : ℕ)

structure Frame (n k cap b : ℕ) where
  colors : Vector (Finset (Fin n)) b
  censors : Vector (Finset (Fin n)) k
  boxes : Vector (Box (Record n) cap) k
  policies : Vector (Option (Departure n)) k
  scratch : Vector (WorkSlot n cap) k

/-- The fixed program uses searchable descriptions of recognizable H and J,
plus a local score evaluator on a *physical* reference array. A test may
look up persistent colors, censors and earlier archive tags for those records.
The static callbacks cannot see the input suffix or unarchived old records. -/
structure CopyCode (n k cap b : ℕ) where
  group : Fin k→Fin k
  ref : Fin k→Vector Bool k→Record n→Bool
  candidate : Vector (Finset (Fin n)) b→Fin k→Vector Bool k→Record n→Bool
  originalRate : Fin k→ℚ
  referenceRate : Fin k→ℕ→ℚ
  prefixRates : Fin k→ℕ→ℚ
  degreeLimit : Fin k→ℕ→ℚ
  score : Vector (Finset (Fin n)) b→Vector (Finset (Fin n)) k→Vector (Box (Record n) cap) k→
    Fin k→ℕ→List (Record n)→Fin n→ℚ
  units : Record n→ℕ
  radius : ℕ
  weightBound : ℕ

def emptyFrame (colors : Vector (Finset (Fin n)) b) : Frame n k cap b :=
  ⟨colors,Vector.replicate k ∅,Vector.replicate k (.live [] (by simp)),Vector.replicate k none,
   Vector.replicate k (.frozen ⟨Vector.replicate n 0,Vector.replicate n 0,Vector.replicate n false⟩)⟩

def surviving (X : Finset (Fin n)) (x : Record n) : Bool := decide (x.edge.lo∉X ∧ x.edge.hi∉X)

def visible (code : CopyCode n k cap b) (fr : Frame n k cap b) (g : Fin k) : List (Record n) :=
  (sourceRows fr.boxes).filter (fun x=>code.ref g (knownTags fr.boxes x) x)

def groupMap {A : Type*} (code : CopyCode n k cap b) (g : Fin k) (x : Vector A k)
    (f : Fin k→A→A) : Vector A k :=
  Vector.ofFn (fun j=>if code.group j=g then f j x[j.val] else x[j.val])

@[simp] theorem groupMap_at {A : Type*} (code : CopyCode n k cap b) (g j : Fin k) (x : Vector A k)
    (f : Fin k→A→A) : (groupMap code g x f)[j.val]=(if code.group j=g then f j x[j.val] else x[j.val]) := by
  simp [groupMap]

def replaySlot (prior : WorkSlot n cap) (rows : List (Record n)) : WorkSlot n cap :=
  match prior with
  | .frozen s=>if h : rows.length≤cap then .reference s (.live rows h) else .stopped
  | _=>.stopped

def frozenStatus (old : WorkSlot n cap) (stages : ℕ) : Option (Departure n) :=
  match old with
  | .frozen s=>some ⟨stages,s.stamp⟩
  | _=>none

/-- Zero-length close/freeze actions occur at genuine stage boundaries.
Their order is prescribed by the quota program, and no unseen record is
examined when replaying a previously retained marker. -/
noncomputable def enterWindow (code : CopyCode n k cap b) (window : Window k)
    (s : Frame n k cap b) : PMF (Frame n k cap b) :=
  match window with
  | .mark g =>
    (replayCoins (code.originalRate g) (visible code s g)).map
      (fun hits=>{s with censors:=s.censors.set g.val (killedBy hits)})
  | .reference g i =>
    let old:=(visible code s g).filter (surviving s.censors[g.val])
    (replayCoins (code.referenceRate g i) old).map (fun hits=>
      {s with scratch:=groupMap code g s.scratch (fun _ prior=>replaySlot prior hits)})
  | .candidates g i =>
    PMF.pure {s with scratch:=groupMap code g s.scratch (fun j prior=>
      openCandidates i (code.score s.colors s.censors s.boxes j i) prior)}
  | .degrees g _ =>
    PMF.pure {s with scratch:=groupMap code g s.scratch (fun _ prior=>openDegrees prior)}
  | .close g i =>
    PMF.pure {s with scratch:=groupMap code g s.scratch (fun j prior=>completeStage i (code.degreeLimit j i) prior)}
  | .freeze g stages =>
    let rules:=groupMap code g s.policies (fun j _=>frozenStatus s.scratch[j.val] stages)
    let scratch:=groupMap code g s.scratch (fun _ _=>.frozen ⟨Vector.replicate n 0,Vector.replicate n 0,Vector.replicate n false⟩)
    PMF.pure {s with policies:=rules, scratch:=scratch}

/-- Votes are computed once, and then used both to store original records
and to recognize the active reference/candidate graph on the current label. -/
def applyPhysical (code : CopyCode n k cap b) (w : Option (Window k)) (s : Frame n k cap b)
    (votes : Vector Bool k) (r : Record n) : Frame n k cap b :=
  let base := {s with boxes:=saveVotes s.boxes votes r}
  match w with
  | some (.mark g) =>
    if code.ref g votes r then
      {base with censors:=s.censors.set g.val (insert r.edge.lo (insert r.edge.hi s.censors[g.val]))} else base
  | some (.reference g _) =>
    let yes:=code.ref g votes r && surviving s.censors[g.val] r
    {base with scratch:=groupMap code g s.scratch (fun _ prior=>onArrival prior yes r)}
  | some (.candidates g _) | some (.degrees g _) =>
    {base with scratch:=groupMap code g s.scratch (fun j prior=>onArrival prior (code.candidate s.colors j votes r) r)}
  | _=>base

theorem physical_boxes (code : CopyCode n k cap b) (w : Option (Window k)) (s : Frame n k cap b)
    (votes : Vector Bool k) (r : Record n) :
    (applyPhysical code w s votes r).boxes=saveVotes s.boxes votes r := by
  cases w with
  | none => rfl
  | some w => cases w <;> simp [applyPhysical];split <;> rfl

noncomputable def offerWindow (code : CopyCode n k cap b) (w : Option (Window k)) (s : Frame n k cap b)
    (r : Record n) : PMF (Frame n k cap b) :=
  (voteSet (code.candidate s.colors) code.prefixRates s.policies r).map (fun votes=>applyPhysical code w s votes r)

def unpackFrame (code : CopyCode n k cap b) (s : Frame n k cap b) : Finset (Edge n) :=
  let bank : Bank n k cap:=fun j=>s.boxes[j.val]
  fastDecode (retainedGraph bank) (retainedWeight bank code.units) code.radius (code.weightBound*n) ∅

theorem unpackFrame_eq (code : CopyCode n k cap b) (s : Frame n k cap b) :
    unpackFrame code s=finishBank (fun j : Fin k=>s.boxes[j.val]) code.units code.radius code.weightBound :=
  fastDecode_eq ..

/-- A failed copy returns the empty matching. allowed is the explicit guard
on its hard memory budget. It is only evaluated on its current physical state. -/
noncomputable def copyProgram (code : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (allowed : Frame n k cap b→Bool) : QuotaProgram n (Window k) (Option (Frame n k cap b)) where
  start := colors.map (fun c=>let s:=emptyFrame (cap:=cap) c;if allowed s then some s else none)
  enter := fun w state=>match state with
    | none=>PMF.pure none
    | some s=>(enterWindow code w s).map (fun t=>if allowed t then some t else none)
  offer := fun w state r=>match state with
    | none=>PMF.pure none
    | some s=>(offerWindow code w s r).map (fun t=>if allowed t then some t else none)
  finish := fun state=>PMF.pure (state.elim ∅ (unpackFrame code))

noncomputable def knownCopy (code : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (allowed : Frame n k cap b→Bool) (quotas : PMF (List (Window k×ℕ))) : OnePass n :=
  quotaMachine (copyProgram code colors allowed) quotas

end MatchingPTAS.Resources
