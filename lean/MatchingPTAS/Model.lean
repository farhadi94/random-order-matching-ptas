import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Prod

/-! Finite simple edge streams, feasible matchings, and their offline benchmark. -/
namespace MatchingPTAS

/-- Each unordered pair has exactly one allowed orientation. -/
@[ext] structure Edge (n : ℕ) where
  lo : Fin n
  hi : Fin n
  lt : lo < hi
  deriving DecidableEq

instance {n : ℕ} : Fintype (Edge n) :=
  Fintype.ofEquiv {p : Fin n × Fin n // p.1 < p.2}
    { toFun := fun p => ⟨p.val.1, p.val.2, p.property⟩
      invFun := fun e => ⟨(e.lo, e.hi), e.lt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def Edge.Incident {n : ℕ} (e : Edge n) (v : Fin n) : Prop :=
  v = e.lo ∨ v = e.hi

def IsMatching {n : ℕ} (M : Finset (Edge n)) : Prop :=
  ∀ v : Fin n, ∀ e ∈ M, ∀ f ∈ M, e.Incident v → f.Incident v → e = f

theorem isMatching_empty {n : ℕ} : IsMatching (∅ : Finset (Edge n)) := by
  simp [IsMatching]

theorem IsMatching.mono {n : ℕ} {M N : Finset (Edge n)}
    (h : IsMatching M) (sub : N ⊆ M) : IsMatching N :=
  fun v e he f hf => h v e (sub he) f (sub hf)

/-- One stream record contains an original edge and its original positive rational weight. -/
structure Record (n : ℕ) where
  edge : Edge n
  weight : ℚ
  positive : 0 < weight
  deriving DecidableEq

/-- An input order contains each edge at most once, regardless of its weight. -/
def SimpleInput {n : ℕ} (s : List (Record n)) : Prop := (s.map Record.edge).Nodup

def Feasible {n : ℕ} (E M : Finset (Edge n)) : Prop := M ⊆ E ∧ IsMatching M

def weight {n : ℕ} (w : Edge n → ℚ) (M : Finset (Edge n)) : ℚ := ∑ e ∈ M, w e

/-- The heaviest feasible matching exists even on an empty input.
The chosen witness is a specification, independent of the arrival order. -/
theorem exists_optimal {n : ℕ} {α : Type*} [LinearOrder α]
    (E : Finset (Edge n)) (value : Finset (Edge n) → α) :
    ∃ M, Feasible E M ∧ ∀ N, Feasible E N → value N ≤ value M := by
  classical
  let choices := E.powerset.filter IsMatching
  have mem (M : Finset (Edge n)) : M ∈ choices ↔ Feasible E M := by
    simp [choices, Feasible]
  obtain ⟨M, hM, hbest⟩ := choices.exists_max_image value
    ⟨∅, (mem _).2 ⟨Finset.empty_subset _, isMatching_empty⟩⟩
  exact ⟨M, (mem _).1 hM, fun N hN => hbest N ((mem _).2 hN)⟩

noncomputable def optimumMatching {n : ℕ} (E : Finset (Edge n)) (w : Edge n → ℚ) :
    Finset (Edge n) := (exists_optimal E (weight w)).choose

theorem optimumMatching_spec {n : ℕ} (E : Finset (Edge n)) (w : Edge n → ℚ) :
    Feasible E (optimumMatching E w) ∧
    ∀ N, Feasible E N → weight w N ≤ weight w (optimumMatching E w) :=
  (exists_optimal E (weight w)).choose_spec

noncomputable def optimumWeight {n : ℕ} (E : Finset (Edge n)) (w : Edge n → ℚ) : ℚ :=
  weight w (optimumMatching E w)

@[simp] theorem unitWeight {n : ℕ} (M : Finset (Edge n)) :
    weight (fun _ => 1) M = M.card := by simp [weight]

end MatchingPTAS
