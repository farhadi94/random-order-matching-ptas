import MatchingPTAS.DriverPhysicalWindows

/-! A stopped streaming run on original arrivals. The remaining list is an
analysis variable naming unread candidate records. The only algorithmic
state is the finite array state updated by each input batch. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LocalPatterns LoadTransfer Concentration
variable {n m : ℕ}

structure Cursor (n : ℕ) where
  arrays : State n
  unread : List (Edge n)

def advance (cfg : Config n) (H : Finset (Edge n)) (code : Edge n ↪ Fin m) (i : ℕ)
    (pair third : Fin m → Option Bool) (cur : Cursor n) : Cursor n where
  arrays := step cfg i cur.arrays (clockBatch H cur.unread code pair third)
  unread := afterThird cur.unread code pair third

def trace (cfg : Config n) (H : Finset (Edge n)) (xs : List (Edge n)) (code : Edge n ↪ Fin m)
    (pair third : ℕ → Fin m → Option Bool) : ℕ → Cursor n
  | 0 => ⟨initial n,xs⟩
  | i+1 => advance cfg H code i (pair i) (third i) (trace cfg H xs code pair third i)

def batches (cfg : Config n) (H : Finset (Edge n)) (xs : List (Edge n)) (code : Edge n ↪ Fin m)
    (pair third : ℕ → Fin m → Option Bool) (i : ℕ) :=
  clockBatch H (trace cfg H xs code pair third i).unread code (pair i) (third i)

theorem trace_state (cfg : Config n) (H : Finset (Edge n)) (xs : List (Edge n)) (code : Edge n ↪ Fin m)
    (pair third : ℕ → Fin m → Option Bool) (i : ℕ) :
    (trace cfg H xs code pair third i).arrays=run cfg (batches cfg H xs code pair third) i := by
  induction i with
  | zero => rfl
  | succ i ih => change step cfg i _ _ = step cfg i _ _; rw [ih]; rfl

theorem trace_prefix (cfg : Config n) (H : Finset (Edge n)) (xs : List (Edge n)) (code : Edge n ↪ Fin m)
    (a b a' b' : ℕ → Fin m → Option Bool) (i : ℕ) (same : ∀ j < i, a j = a' j ∧ b j = b' j) :
    trace cfg H xs code a b i=trace cfg H xs code a' b' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨ha,hb⟩ := same i (by omega)
    simp only [trace,ha,hb,ih (fun j hj => same j (by omega))]

theorem trace_simple (cfg : Config n) (H : Finset (Edge n)) {xs : List (Edge n)} (hx : xs.Nodup)
    (code : Edge n ↪ Fin m) (pair third : ℕ → Fin m → Option Bool) (i : ℕ) :
    (trace cfg H xs code pair third i).unread.Nodup := by
  induction i with
  | zero => exact hx
  | succ i ih => exact (ih.filter _).filter _

def stageEdges (cfg : Config n) (H : Finset (Edge n)) (xs : List (Edge n)) (code : Edge n ↪ Fin m)
    (pair third : ℕ → Fin m → Option Bool) (i : ℕ) :=
  let cur := trace cfg H xs code pair third i
  internalEdges cur.unread.toFinset (active cur.arrays i)

theorem trace_next_graph (cfg : Config n) (H : Finset (Edge n)) {xs : List (Edge n)} (hx : xs.Nodup)
    (code : Edge n ↪ Fin m) (pair third : ℕ → Fin m → Option Bool) (i : ℕ) (e : Fin u ↪ Edge n)
    (enum : univ.map e=internalEdges (beforeThird (trace cfg H xs code pair third i).unread code (pair i)).toFinset
      (postLoad cfg i (trace cfg H xs code pair third i).arrays (batches cfg H xs code pair third i))) :
    stageEdges cfg H xs code pair third (i+1) =
      physicalNext e (fun j => third i (code (e j))) (cfg.degreeLimit i:ℝ) := by
  let cur := trace cfg H xs code pair third i
  have valid (w : Fin n) : cur.arrays.stamp[w.val] ≤ i := by
    dsimp only [cur]; rw [trace_state]
    exact exit_le cfg (batches cfg H xs code pair third) i w
  exact clock_residual cfg i cur.arrays valid H cur.unread (trace_simple cfg H hx code pair third i)
    code (pair i) (third i) e enum

end MatchingPTAS.SamplingDriver
