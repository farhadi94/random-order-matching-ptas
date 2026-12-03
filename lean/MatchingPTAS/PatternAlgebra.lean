import MatchingPTAS.LocalPatterns
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Field

/-! Square-free polynomials in physical edge indicators. Products use a union of
the two supports, even when the supported patterns overlap. This is the algebra
behind the degree-polynomial substitution and squaring of the local score. -/
namespace MatchingPTAS.LocalPatterns
variable {E : Type*} [DecidableEq E]

def monomial (U S : Finset E) : ℚ := if U ⊆ S then 1 else 0

theorem monomial_union (U V S : Finset E) :
    monomial (U ∪ V) S = monomial U S * monomial V S := by
  simp only [monomial, Finset.union_subset_iff]
  split_ifs <;> simp_all

theorem coeff_monomial (U Q : Finset E) :
    coeff (monomial U) Q = if U = Q then 1 else 0 := by
  classical
  by_cases hsub : U ⊆ Q
  · by_cases heq : U = Q
    · subst Q
      rw [if_pos rfl]
      unfold coeff
      rw [Finset.sum_eq_single U]
      · simp [monomial]
      · intro T hT hn
        have hns : ¬U ⊆ T := fun hh => hn (Finset.Subset.antisymm (Finset.mem_powerset.mp hT) hh)
        simp [monomial,hns]
      · simp
    · have hns : ¬Q ⊆ U := fun hh => heq (Finset.Subset.antisymm hsub hh)
      obtain ⟨e,he,hnot⟩ := Finset.not_subset.mp hns
      rw [if_neg heq]
      apply coeff_zero_of_irrelevant _ _ he
      intro T _
      have iff : U ⊆ insert e T ↔ U ⊆ T :=
        ⟨fun h i hi => (Finset.mem_insert.mp (h hi)).resolve_left (fun h0 => hnot (h0 ▸ hi)),
         fun h => h.trans (Finset.subset_insert _ _)⟩
      simp only [monomial,iff]
  · have hne : U ≠ Q := by rintro rfl; exact hsub Finset.Subset.rfl
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro T hT
    have hns : ¬U ⊆ T := fun ht => hsub (ht.trans (Finset.mem_powerset.mp hT))
    simp [monomial,hns]

structure PatternTerm (E : Type*) where
  support : Finset E
  coefficient : ℚ

def PatternTerm.eval (t : PatternTerm E) (S : Finset E) : ℚ :=
  t.coefficient * monomial t.support S

def PatternTerm.mul (a b : PatternTerm E) : PatternTerm E :=
  ⟨a.support ∪ b.support, a.coefficient * b.coefficient⟩

theorem PatternTerm.eval_mul (a b : PatternTerm E) (S : Finset E) :
    (a.mul b).eval S = a.eval S * b.eval S := by
  simp only [PatternTerm.eval, PatternTerm.mul, monomial_union]
  ring

def expansionValue (P : List (PatternTerm E)) (S : Finset E) : ℚ :=
  (P.map (fun t => t.eval S)).sum

def expandProduct (P Q : List (PatternTerm E)) : List (PatternTerm E) :=
  P.flatMap (fun t => Q.map t.mul)

theorem expansion_product (P Q : List (PatternTerm E)) (S : Finset E) :
    expansionValue (expandProduct P Q) S = expansionValue P S * expansionValue Q S := by
  induction P with
  | nil => simp [expandProduct,expansionValue]
  | cons p P ih =>
    have h : expansionValue (Q.map p.mul) S = p.eval S * expansionValue Q S := by
      clear ih
      induction Q with
      | nil => simp [expansionValue]
      | cons q Q ihQ => simpa [expansionValue,PatternTerm.eval_mul,mul_add] using ihQ
    change expansionValue ((Q.map p.mul) ++ expandProduct P Q) S =
      (p.eval S + expansionValue P S)*expansionValue Q S
    rw [show ∀ A B : List (PatternTerm E), expansionValue (A++B) S =
      expansionValue A S+expansionValue B S from fun A B => by simp [expansionValue],
      h, ih, add_mul]

theorem product_rank {P Q : List (PatternTerm E)} {a b : ℕ}
    (hP : ∀ t ∈ P, t.support.card ≤ a) (hQ : ∀ t ∈ Q, t.support.card ≤ b) :
    ∀ t ∈ expandProduct P Q, t.support.card ≤ a+b := by
  intro t ht
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hP _ hp) (hQ _ hq))

end MatchingPTAS.LocalPatterns
