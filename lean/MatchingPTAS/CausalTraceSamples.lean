import MatchingPTAS.CausalOriginalHistory
import MatchingPTAS.SamplingCall
import MatchingPTAS.CausalCallPriceRoute

/-! Concrete extraction of the paper's stage inputs and outer comparison
data from one chronological trace, including reference replay. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength SamplingDriver Acquisition PriceRound LocalPatterns
variable {n k cap b : ℕ}

def events (h : OriginalHistory n k cap b) := h.history.reverseEvents.reverse

def eventRows (t : PhysicalEvent n k cap b) : List (Record n) :=
  match t.step with | .arrival _ x=>[x] | _=>[]

def trainingRows (t : PhysicalEvent n k cap b) : List (Record n) :=
  match t.step with | .arrival (some _) x=>[x] | _=>[]

def isMark (g : Fin k) (t : PhysicalEvent n k cap b) : Bool :=
  match t.step with | .boundary (.mark j)=>decide (g=j) | _=>false

def beforeMark (g : Fin k) (h : OriginalHistory n k cap b) :=
  (events h).takeWhile fun t=>!(isMark g t)

def markerRows (cfg : CopyCode n k cap b) (g : Fin k) (t : PhysicalEvent n k cap b) : List (Record n) :=
  match t.step with
  | .boundary (.mark j)=>if j=g then t.replay else []
  | .arrival (some (.mark j)) x=>match t.votes with
    | some bits=>if j=g ∧ cfg.ref g bits x then [x] else []
    | none=>[]
  | _=>[]

def markersAt (cfg : CopyCode n k cap b) (g : Fin k) (h : OriginalHistory n k cap b) :=
  edgeSet ((events h).flatMap (markerRows cfg g)).toFinset

def referenceRows (c : CopyCode n k cap b) (g : Fin k) (i : ℕ) (t : PhysicalEvent n k cap b) : List (Record n) :=
  match t.step with
  | .boundary (.reference j a)=>if j=g ∧ a=i then t.replay else []
  | .arrival (some (.reference j a)) x=>match t.before,t.votes with
    | some before,some bits=>if j=g ∧ a=i ∧ c.ref g bits x ∧ surviving before.censors[g.val] x then [x] else []
    | _,_=>[]
  | _=>[]

def candidateRow (c : CopyCode n k cap b) (j : Fin k) (t : PhysicalEvent n k cap b) : List (Edge n) :=
  match t.step,t.before,t.votes with
  | .arrival _ x,some before,some bits=>if c.candidate before.colors j bits x then [x.edge] else []
  | _,_,_=>[]

def stageRows (degrees : Bool) (g : Fin k) (i : ℕ) (t : PhysicalEvent n k cap b) : Bool :=
  match t.step with
  | .arrival (some (.candidates j a)) _=>!degrees && decide (j=g ∧ a=i)
  | .arrival (some (.degrees j a)) _=>degrees && decide (j=g ∧ a=i)
  | _=>false

def stageInput (c : CopyCode n k cap b) (j : Fin k) (h : OriginalHistory n k cap b) (i : ℕ) : Batch n :=
  let g:=c.group j
  let ordered:=events h
  { reference:=edgeSet (ordered.flatMap (referenceRows c g i)).toFinset
    second:=(ordered.filter (stageRows false g i)).flatMap (candidateRow c j)
    third:=(ordered.filter (stageRows true g i)).flatMap (candidateRow c j) }

def afterFreeze (g : Fin k) (h : OriginalHistory n k cap b) : List (PhysicalEvent n k cap b) :=
  ((events h).dropWhile (fun t=>match t.step with
    | .boundary (.freeze j _)=>decide (j≠g)
    | _=>true)).drop 1

def acquisitionInput (c : CopyCode n k cap b) (j : Fin k) (h : OriginalHistory n k cap b) : Input n :=
  ⟨stageInput c j h,(afterFreeze (c.group j) h).flatMap (candidateRow c j)⟩

structure Extraction (k b : ℕ) where
  outerGroup : ℕ → Fin k
  innerGroup : ℕ → ℕ → Fin k
  outerDegree : ℕ → ℕ
  seedLength : ℕ → ℕ
  seedBits : ℕ → List (Fin b)
  sideBit : ℕ → Fin b
  innerDegree : ℕ → ℕ → ℕ

def traceExtras (c : CopyCode n k cap b) (code : Extraction k b) (r : ℝ) (h : OriginalHistory n k cap b) :
    TraceExtras n :=
  { samples:=fun o=>
      { X:=coveredVertices (markersAt c (code.outerGroup o) h)
        d:=code.outerDegree o,L:=code.seedLength o
        zs:=(code.seedBits o).map (cutBit h.history.colors)
        χ:=cutBit h.history.colors (code.sideBit o)
        elapsed:=fun i=>edgeSet ((beforeMark (code.innerGroup o i) h).flatMap eventRows).toFinset
        markers:=fun i=>markersAt c (code.innerGroup o i) h
        degrees:=code.innerDegree o }
    prefixEdges:=edgeSet ((events h).flatMap trainingRows).toFinset
    scale:=r }

def traceSampleLaw (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (ss : List (Window k × Request)) (G : GraphInput n)
    (code : Extraction k b) (r : ℝ) : PMF (SampledRun n k cap b G) :=
  (originalHistoryLaw c colors guard ss G).map (fun h=>liftFrame G h.frame (traceExtras c code r h))

theorem exact_sampled_frames (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (ss : List (Window k × Request)) (G : GraphInput n)
    (code : Extraction k b) (r : ℝ) :
    (traceSampleLaw c colors guard ss G code r).map SampledRun.observed=
      frameLaw c colors guard (drawPlan G.records.card ss) G :=
  original_augmented_law c colors guard ss G (traceExtras c code r)

end MatchingPTAS.CausalCall
