import MatchingPTAS.Stream
import Mathlib.Tactic

/-! # A physical stream clock for a bounded integer matching copy

A block quota is drawn independently of the incoming permutation. Only a single
current quota and the pending schedule are used. A zero-length window still
executes its boundary action, including at initialization or after the last
physical label. No input label appears in this scheduler state.
-/
namespace MatchingPTAS.Resources
variable {J : Type*}

structure ClockPC (J : Type*) where
  current : Option (J×ℕ)
  tail : List (J×ℕ)

/-- The counter in current is the number of labels after the one now due.
Run every empty-window boundary and stop as soon as a positive quota starts.
The list of boundary IDs is temporary; its total length across a run is at
most the number of prescribed windows. -/
def advance : List (J×ℕ)→List J×ClockPC J
  | [] => ([],⟨none,[]⟩)
  | (c,0)::tail => let (starts,pc) := advance tail; (c::starts,pc)
  | (c,k+1)::tail => ([c],⟨some (c,k),tail⟩)

/-- A single edge is consumed using the old current window. -/
def afterOne (pc : ClockPC J) : List J×ClockPC J :=
  match pc.current with
  | none => ([],pc)
  | some (_,0) => advance pc.tail
  | some (j,k+1) => ([],⟨some (j,k),pc.tail⟩)

def expand (plan : List (J×ℕ)) : List J := plan.flatMap (fun q=>List.replicate q.2 q.1)

def outstanding (pc : ClockPC J) : List J :=
  match pc.current with
  | none=>[]
  | some (j,k)=>List.replicate (k+1) j ++ expand pc.tail

theorem advance_labels (p : List (J×ℕ)) : outstanding (advance p).2=expand p := by
  induction p with
  | nil => rfl
  | cons q rest ih =>
    obtain ⟨j,k⟩ := q
    cases k with
    | zero => simpa [advance,expand] using ih
    | succ k => simp [advance,outstanding,expand]

theorem advance_budget (p : List (J×ℕ)) : (advance p).1.length+(advance p).2.tail.length=p.length := by
  induction p with
  | nil => rfl
  | cons q rest ih =>
    obtain ⟨j,k⟩ := q
    cases k with
    | zero => simp [advance];omega
    | succ k => simp [advance,Nat.add_comm]

theorem afterOne_labels (pc : ClockPC J) :
    outstanding (afterOne pc).2=(outstanding pc).tail := by
  obtain ⟨o,rest⟩ := pc
  cases o with
  | none => rfl
  | some p =>
    obtain ⟨j,k⟩ := p
    cases k with
    | zero => exact advance_labels rest
    | succ k => simp [afterOne,outstanding,List.replicate_succ]

theorem afterOne_budget (pc : ClockPC J) : (afterOne pc).1.length+(afterOne pc).2.tail.length=pc.tail.length := by
  rcases pc with ⟨_|⟨j,_|k⟩,rest⟩ <;> simp [afterOne,advance_budget]

theorem due (pc : ClockPC J) : (outstanding pc).head?=pc.current.map Prod.fst := by
  rcases pc with ⟨_|⟨j,k⟩,rest⟩ <;> simp [outstanding,List.replicate_succ]

/-- Walk initialized by the realized public quotas. -/
def clockAt (plan : List (J×ℕ)) : ℕ→ClockPC J
  | 0 => (advance plan).2
  | i+1 => (afterOne (clockAt plan i)).2

theorem clockAt_labels (plan : List (J×ℕ)) (i : ℕ) :
    outstanding (clockAt plan i)=(expand plan).drop i := by
  induction i with
  | zero => simp [clockAt,advance_labels]
  | succ i ih => simp [clockAt,afterOne_labels,ih,List.tail_drop]

theorem clockAt_budget (plan : List (J×ℕ)) (i : ℕ) :
    (clockAt plan i).tail.length≤plan.length := by
  induction i with
  | zero => have := advance_budget plan;simp only [clockAt];omega
  | succ i ih => have := afterOne_budget (clockAt plan i);simp only [clockAt];omega

/-- Fixed causally phased one-pass machine. Randomized transition and phase
entrance only receive the current physical record or a boundary ID, along
with the finite retained payload. The transition has no suffix oracle. -/
structure QuotaProgram (n : ℕ) (J W : Type) where
  start : PMF W
  enter : J→W→PMF W
  offer : Option J→W→Record n→PMF W
  finish : W→PMF (Finset (Edge n))

noncomputable def atEntries {W : Type} (enter : J→W→PMF W) (p : PMF W) : List J→PMF W
  | [] => p
  | x::xs=>atEntries enter (p.bind (enter x)) xs

noncomputable def quotaMachine {n : ℕ} {J W : Type} (pr : QuotaProgram n J W)
    (law : PMF (List (J×ℕ))) : OnePass n where
  State := ClockPC J×W
  start := law.bind fun plan=>
    let out:=advance plan
    (atEntries pr.enter pr.start out.1).map (fun w=>(out.2,w))
  step := fun state label=>
    let old:=state.1
    let out:=afterOne old
    let body:=pr.offer (old.current.map Prod.fst) state.2 label
    (atEntries pr.enter body out.1).map (fun w=>(out.2,w))
  finish := fun state=>pr.finish state.2

/-- The scheduler consumes every label in the indicated block exactly once,
independently of all random choices made by the payload. -/
theorem chronological_phase (plan : List (J×ℕ)) (i : ℕ) :
    (clockAt plan i).current.map Prod.fst=((expand plan).drop i).head? := by
  rw [←due,clockAt_labels]

end MatchingPTAS.Resources
