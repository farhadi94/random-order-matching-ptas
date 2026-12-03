import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-! The exact expansion of a local eligibility test before replacing degree cutoffs
by polynomials. Coordinates are distinct physical edges. -/
namespace MatchingPTAS.LocalPatterns

variable {E : Type*} [DecidableEq E]

/-- The coefficient of one edge set in the multilinear expansion of a set function. -/
def coeff (f : Finset E → ℚ) (S : Finset E) : ℚ :=
  ∑ T ∈ S.powerset, (-1 : ℚ) ^ (S \ T).card * f T

private theorem coeff_insert (f : Finset E → ℚ) {e : E} {S : Finset E} (he : e ∉ S) :
    coeff f (insert e S) = coeff (fun T => f (insert e T) - f T) S := by
  unfold coeff
  rw [Finset.sum_powerset_insert he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hte : e ∉ T := fun ht => he (Finset.mem_powerset.mp hT ht)
  have he' : e ∉ S \ T := fun ht => he (Finset.mem_sdiff.mp ht).1
  rw [Finset.insert_sdiff_of_notMem _ hte, Finset.card_insert_of_notMem he',
    Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem he, pow_succ]
  ring

/-- The sum of the coefficients of every observed subgraph reconstructs the
eligibility score exactly on the full graph. -/
theorem reconstruct (S : Finset E) (f : Finset E → ℚ) :
    ∑ Q ∈ S.powerset, coeff f Q = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [coeff]
  | @insert e S he ih =>
    rw [Finset.sum_powerset_insert he, ih]
    have h (Q : Finset E) (hq : Q ∈ S.powerset) :
        coeff f (insert e Q) = coeff (fun T => f (insert e T) - f T) Q :=
      coeff_insert f (fun ht => he (Finset.mem_powerset.mp hq ht))
    rw [Finset.sum_congr rfl h, ih]
    ring

/-- If changing the presence of a particular edge cannot change the rooted test
on any subgraph, that edge cancels the coefficient of the whole pattern. -/
theorem coeff_zero_of_irrelevant (f : Finset E → ℚ) (Q : Finset E) {e : E} (he : e ∈ Q)
    (irrelevant : ∀ T ⊆ Q.erase e, f (insert e T) = f T) : coeff f Q = 0 := by
  conv_lhs => rw [← Finset.insert_erase he]
  rw [coeff_insert f (Finset.notMem_erase e Q)]
  apply Finset.sum_eq_zero
  intro T hT
  simp [irrelevant T (Finset.mem_powerset.mp hT)]

end MatchingPTAS.LocalPatterns
