import MatchingPTAS.ImprovementPacking
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-! # Exact finite counts of local seed events

A fair vertex bit assignment has `2 ^ |V|` equally likely outcomes. An
isolation test prescribes the bits on its closed neighborhood. We show
that jointly passing any separated family of such tests fixes exactly
the sum of their read-set sizes. The count allows arbitrary prescribed
bits, not just the particular inside/outside isolation patterns.
-/

namespace MatchingPTAS.Improvement

variable {I V : Type*} [DecidableEq V] [Fintype V]

/-- Once the bits on `S` are required, all choices on its complement
extend uniquely to a complete admissible assignment. -/
def extensionsEquiv (S : Finset V) (required : V → Bool) :
    {f : V → Bool // ∀ v ∈ S, f v = required v} ≃ (↥(Sᶜ) → Bool) where
  toFun f v := f.val v
  invFun g := ⟨fun v => if h : v ∈ S then required v else g ⟨v, Finset.mem_compl.mpr h⟩,
    fun v hv => by simp [hv]⟩
  left_inv f := by
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ S
    · simp [hv, f.property v hv]
    · simp [hv]
  right_inv g := by
    funext v
    simp [Finset.mem_compl.mp v.property]

theorem count_extensions (S : Finset V) (required : V → Bool) :
    Nat.card {f : V → Bool // ∀ v ∈ S, f v = required v} =
      2 ^ (Fintype.card V - S.card) := by
  rw [Nat.card_congr (extensionsEquiv S required), Nat.card_eq_fintype_card, Fintype.card_fun]
  simp

variable [DecidableEq I]

/-- Exact joint acceptance count under uniform fair bits. It applies to
every subfamily of a separated family; hence these events are mutually
independent in the uniform product experiment. -/
theorem count_separated_assignments (chosen : Finset I) (reads : I → Finset V)
    (required : I → V → Bool) (sep : Separated chosen reads) :
    Nat.card {f : V → Bool // ∀ i ∈ chosen, ∀ v ∈ reads i, f v = required i v} =
      2 ^ (Fintype.card V - ∑ i ∈ chosen, (reads i).card) := by
  classical
  let S := chosen.biUnion reads
  let owner (v : V) (hv : v ∈ S) := (Finset.mem_biUnion.mp hv).choose
  have owns {v : V} (hv : v ∈ S) : owner v hv ∈ chosen ∧ v ∈ reads (owner v hv) :=
    (Finset.mem_biUnion.mp hv).choose_spec
  let target (v : V) := if hv : v ∈ S then required (owner v hv) v else false
  have compatible (i : I) (hi : i ∈ chosen) (v : V) (hv : v ∈ reads i) :
      target v = required i v := by
    have hs : v ∈ S := Finset.mem_biUnion.mpr ⟨i, hi, hv⟩
    have howner : owner v hs = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (sep _ (owns hs).1 i hi hne) (owns hs).2 hv
    simp [target, hs, howner]
  have equiv (f : V → Bool) :
      (∀ i ∈ chosen, ∀ v ∈ reads i, f v = required i v) ↔
        ∀ v ∈ S, f v = target v := by
    constructor
    · intro h v hv
      exact (h _ (owns hv).1 v (owns hv).2).trans (compatible _ (owns hv).1 v (owns hv).2).symm
    · intro h i hi v hv
      exact (h v (Finset.mem_biUnion.mpr ⟨i, hi, hv⟩)).trans (compatible i hi v hv)
  have sc : S.card = ∑ i ∈ chosen, (reads i).card := Finset.card_biUnion sep
  rw [Nat.card_congr (Equiv.subtypeEquivRight equiv), count_extensions, sc]

end MatchingPTAS.Improvement
