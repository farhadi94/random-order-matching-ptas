import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat

/-! The conditional law of finite arrival clocks after observing a prefix. Uniform
clocks on a common dyadic grid suffice for a fixed partition with dyadic boundaries.
Every transcript below records the time of each revealed edge and specifies which
edges remain unseen. -/
namespace MatchingPTAS.ClockHistory

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]

/-- The observed clock time of each revealed edge; an unseen edge has a clock in
the same remaining interval. -/
def allowed (seen : ι → Option τ) (remaining : Finset τ) (e : ι) : Finset τ :=
  match seen e with
  | some t => {t}
  | none => remaining

omit [DecidableEq τ] in
theorem history_possible (seen : ι → Option τ) {remaining : Finset τ}
    (h : remaining.Nonempty) : (Fintype.piFinset (allowed seen remaining)).Nonempty := by
  classical
  apply Fintype.piFinset_nonempty.mpr
  intro e
  cases hx : seen e with
  | none => simpa [allowed, hx] using h
  | some t => simp [allowed, hx]

/-- In a uniform product of finite clocks, conditioning on the complete prefix
transcript leaves all coordinates independent, with the stated one-coordinate laws.
The test set at each edge can depend on the fixed transcript. -/
theorem conditional_rectangle (seen : ι → Option τ) (remaining : Finset τ)
    (test : ι → Finset τ) (remaining_nonempty : remaining.Nonempty) :
    (Fintype.piFinset (allowed seen remaining)).Nonempty ∧
    ((Fintype.piFinset (allowed seen remaining) ∩ Fintype.piFinset test).card : ℚ) /
      (Fintype.piFinset (allowed seen remaining)).card =
    ∏ e, (((allowed seen remaining e ∩ test e).card : ℚ) / (allowed seen remaining e).card) := by
  classical
  refine ⟨history_possible seen remaining_nonempty, ?_⟩
  rw [← Fintype.piFinset_inter, Fintype.card_piFinset, Fintype.card_piFinset,
    Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]


end MatchingPTAS.ClockHistory
