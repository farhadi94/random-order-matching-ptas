import MatchingPTAS.PatternAlgebra
import Mathlib.Algebra.Polynomial.Inductions

/-! Substitution of a polynomial in a vertex degree by a finite sum of physical
edge indicators. The rank bound depends solely on the polynomial, uniformly in
the input graph and the set of incident labels. -/
namespace MatchingPTAS.LocalPatterns
variable {E : Type*} [DecidableEq E]

def constTerms (c : ℚ) : List (PatternTerm E) := [⟨∅, c⟩]

theorem eval_constTerms (c : ℚ) (S : Finset E) :
    expansionValue (constTerms c) S = c := by simp [constTerms,expansionValue,PatternTerm.eval,monomial]

theorem eval_append (P Q : List (PatternTerm E)) (S : Finset E) :
    expansionValue (P++Q) S = expansionValue P S + expansionValue Q S := by simp [expansionValue]

def powers (P : List (PatternTerm E)) : ℕ → List (PatternTerm E)
  | 0 => constTerms 1
  | k+1 => expandProduct (powers P k) P

theorem eval_powers (P : List (PatternTerm E)) (S : Finset E) (k : ℕ) :
    expansionValue (powers P k) S = (expansionValue P S)^k := by
  induction k with
  | zero => simp [powers,eval_constTerms]
  | succ k ih => rw [powers, expansion_product, ih, pow_succ]

def degreeTerms (labels : List E) : List (PatternTerm E) :=
  labels.map (fun e => ⟨{e},1⟩)

def selectedDegree (labels : List E) (S : Finset E) := (labels.filter (fun e => decide (e ∈ S))).length

theorem eval_degreeTerms (labels : List E) (S : Finset E) :
    expansionValue (degreeTerms labels) S = (selectedDegree labels S : ℚ) := by
  induction labels with
  | nil => simp [degreeTerms,expansionValue,selectedDegree]
  | cons a labels ih =>
    change (PatternTerm.mk {a} 1).eval S + expansionValue (degreeTerms labels) S = _
    rw [ih]
    by_cases ha : a ∈ S <;> simp [PatternTerm.eval,monomial,selectedDegree,ha,add_comm]

private theorem power_rank {P : List (PatternTerm E)} (d : ℕ)
    (hp : ∀ t ∈ P, t.support.card ≤ d) (k : ℕ) :
    ∀ t ∈ powers P k, t.support.card ≤ k*d := by
  induction k with
  | zero => simp [powers,constTerms]
  | succ k ih =>
    simpa only [powers,Nat.succ_mul] using product_rank ih hp

/-- P(degree) can be expanded before sampling. Different occurrences of the same
physical edge in a term require only one inclusion indicator. -/
theorem polynomial_in_degree (P : Polynomial ℚ) :
    ∃ d : ℕ, ∀ {E : Type} [DecidableEq E] (labels : List E), ∃ terms : List (PatternTerm E),
      (∀ S, expansionValue terms S = P.eval (selectedDegree labels S : ℚ)) ∧
      (∀ t ∈ terms, t.support.card ≤ d) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨a,ha⟩ := ihp
    obtain ⟨b,hb⟩ := ihq
    refine ⟨max a b,fun {E} _ labels => ?_⟩
    obtain ⟨p,hp,hpr⟩ := ha labels
    obtain ⟨q,hq,hqr⟩ := hb labels
    refine ⟨p++q,fun S => by rw [eval_append,hp,hq,Polynomial.eval_add],?_⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (fun h => (hpr t h).trans (le_max_left _ _))
      (fun h => (hqr t h).trans (le_max_right _ _))
  | monomial k c =>
    refine ⟨k,fun {E} _ labels => ?_⟩
    let P := degreeTerms labels
    refine ⟨expandProduct (constTerms c) (powers P k),fun S => ?_,?_⟩
    · simp [expansion_product, eval_constTerms, eval_powers, P, eval_degreeTerms]
    · have deg : ∀ t ∈ P, t.support.card ≤ 1 := by
        intro t ht
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
        simp
      have hc : ∀ t ∈ (constTerms c : List (PatternTerm E)), t.support.card ≤ 0 := by simp [constTerms]
      simpa using product_rank hc (power_rank 1 deg k)

end MatchingPTAS.LocalPatterns
