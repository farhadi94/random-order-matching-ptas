import MatchingPTAS.PatternScore
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! # Uniform finite rational coefficients for the actual rooted score

For a support of bounded size the inclusion-exclusion formula consults
only boundedly many Boolean test answers and boundedly many evaluations
of the fixed rational polynomial. Thus its score coefficients have one
common fixed denominator, independent of n, labels, and the test table.
-/
namespace MatchingPTAS.Resources
open LocalPatterns

private def values (base : ℚ) (op : ℚ→ℚ→ℚ) (S : Finset ℚ) : ℕ → Finset ℚ
  | 0 => {base}
  | t+1 => values base op S t ∪ S.biUnion (fun a => (values base op S t).image (op a))

private theorem values_mono (base : ℚ) (op : ℚ→ℚ→ℚ) (S : Finset ℚ) : Monotone (values base op S) :=
  monotone_nat_of_le_succ fun _ => Finset.subset_union_left

private theorem sum_in {I : Type*} (T : Finset I) (f : I→ℚ) (S : Finset ℚ)
    (mem : ∀i∈T,f i∈S) : ∑i∈T,f i ∈ values 0 (·+·) S T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [values]
  | @insert i T hn ih =>
    rw [Finset.sum_insert hn,Finset.card_insert_of_notMem hn]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f i,mem _ (Finset.mem_insert_self ..),
      Finset.mem_image_of_mem _ (ih (fun j hj => mem _ (Finset.mem_insert_of_mem hj)))⟩)

private theorem prod_in {I : Type*} (T : Finset I) (f : I→ℚ) (S : Finset ℚ)
    (mem : ∀i∈T,f i∈S) : ∏i∈T,f i ∈ values 1 (·*·) S T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [values]
  | @insert i T hn ih =>
    rw [Finset.prod_insert hn,Finset.card_insert_of_notMem hn]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f i,mem _ (Finset.mem_insert_self ..),
      Finset.mem_image_of_mem _ (ih (fun j hj => mem _ (Finset.mem_insert_of_mem hj)))⟩)

private def coeffValues (S : Finset ℚ) (D : ℕ) :=
  values 0 (·+·) (S ∪ S.image Neg.neg) (2^D)

private theorem coeff_in {I : Type*} [DecidableEq I] (q : Finset I) (D : ℕ) (size : q.card≤D)
    (f : Finset I→ℚ) (S : Finset ℚ) (inS : ∀u⊆q,f u∈S) : coeff f q ∈ coeffValues S D := by
  unfold coeff coeffValues
  apply values_mono _ _ _ (show q.powerset.card≤2^D by simpa using Nat.pow_le_pow_right (by decide : 0<2) size)
  apply sum_in; intro u hu
  have h := inS u (Finset.mem_powerset.mp hu)
  rcases neg_one_pow_eq_or ℚ (q\u).card with pos | neg
  · rw [pos,one_mul]; exact Finset.mem_union_left _ h
  · rw [neg,neg_one_mul]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

private def rawValues (P : Polynomial ℚ) (D : ℕ) : Finset ℚ :=
  let fs := (Finset.range (D+1)).image (fun j : ℕ => P.eval (j:ℚ))
  let products := values 1 (·*·) fs (2*D)
  let coefficients := coeffValues {0,1} D
  values 0 (·+·) (coefficients.biUnion (fun x => products.image (x*·))) (2^D)

private theorem raw_in {n : ℕ} (P : Polynomial ℚ) (K D : ℕ) (f : Finset (Edge n)→ℚ)
    (bool : ∀Q, f Q=0 ∨ f Q=1) (S : Finset (Edge n)) (size : S.card≤D) :
    rawScore P f K S ∈ rawValues P D := by
  classical
  unfold rawScore rawValues
  apply values_mono 0 (·+·) _ (show (S.powerset.filter (fun Q => Q.card≤K)).card≤2^D from
    (Finset.card_filter_le ..).trans (by rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by decide) size))
  apply sum_in
  intro Q hQ
  have small := (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1)).trans size
  apply Finset.mem_biUnion.mpr
  refine ⟨coeff f Q,coeff_in Q D small f {0,1} (fun u _ => by simpa using bool u),?_⟩
  apply Finset.mem_image_of_mem
  apply values_mono 1 (·*·) _ ((card_coveredVertices_le _).trans (Nat.mul_le_mul_left _ small))
  apply prod_in
  intro v _
  apply Finset.mem_image_of_mem
  have inc : (incident S v).card ≤ S.card := Finset.card_le_card (fun e h => (Finset.mem_filter.mp h).1)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (inc.trans size))

/-- Fixed palette covering every nonzero actual squared-score coefficient. -/
theorem squared_coefficient_palette (P : Polynomial ℚ) (K : ℕ) :
    ∃D,∃S : Finset ℚ,∀ {n : ℕ} (f : Finset (Edge n)→ℚ), (∀Q,f Q=0 ∨ f Q=1) →
      ∀ Q : Finset (Edge n),
       (Q.card≤D ∨ coeff (fun T => rawScore P f K T ^ 2) Q=0) ∧
       coeff (fun T => rawScore P f K T ^ 2) Q∈S := by
  obtain ⟨D,rank⟩ := squaredScore_rank P K
  let raw := rawValues P D
  let S := coeffValues (raw.image (fun x => x^2)) D
  refine ⟨D,insert 0 S,?_⟩
  intro n f bool Q
  by_cases small : Q.card≤D
  · refine ⟨.inl small,Finset.mem_insert_of_mem ?_⟩
    apply coeff_in Q D small
    intro u hu
    exact Finset.mem_image_of_mem _ (raw_in P K D f bool u ((Finset.card_le_card hu).trans small))
  · have hz := (rank Q f).coeff_zero (Finset.Subset.rfl) (Nat.lt_of_not_ge small)
    exact ⟨.inr hz,hz ▸ Finset.mem_insert_self ..⟩

theorem common_precision (S : Finset ℚ) : ∃ d A : ℕ,0<d ∧
    ∀ q∈S,∃z : ℤ,q=z/(d:ℚ) ∧ |z| ≤ (A:ℤ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,0,by decide,by simp⟩
  | @insert q S hn ih =>
    obtain ⟨d,A,pd,encode⟩ := ih
    refine ⟨q.den*d,max (q.num.natAbs*d) (A*q.den),Nat.mul_pos q.pos pd,?_⟩
    intro y hy
    have d0 : (d:ℚ)≠0 := Nat.cast_ne_zero.mpr pd.ne'
    have q0 : (q.den:ℚ)≠0 := Nat.cast_ne_zero.mpr q.pos.ne'
    rcases Finset.mem_insert.mp hy with rfl | hs
    · refine ⟨y.num*(d:ℤ),?_,?_⟩
      · have val := y.num_div_den
        push_cast
        field_simp at val ⊢; nlinarith
      · have b : y.num.natAbs*d≤max (y.num.natAbs*d) (A*y.den) := Nat.le_max_left _ _
        rw [show |y.num*(d:ℤ)| = ((y.num.natAbs*d:ℕ):ℤ) by simp [abs_mul]]
        exact_mod_cast b
    · obtain ⟨z,hz,hbound⟩ := encode y hs
      refine ⟨z*(q.den:ℤ),?_,?_⟩
      · rw [hz]; push_cast; field_simp
      · have h := mul_le_mul_of_nonneg_right hbound (Int.natCast_nonneg q.den)
        have lim : (A*q.den : ℕ) ≤ max (q.num.natAbs*d) (A*q.den) := Nat.le_max_right _ _
        simpa only [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),Nat.cast_mul] using
          h.trans (by exact_mod_cast lim : (A:ℤ)*q.den ≤ (max (q.num.natAbs*d) (A*q.den):ℕ))

/-- Single denominator and bounded signed numerators for all graphs, all
vertex IDs and all Boolean test tables, with fixed estimator parameters. -/
theorem squared_coefficient_precision (P : Polynomial ℚ) (K : ℕ) :
    ∃ D d A : ℕ, 0<d ∧ ∀ {n : ℕ} (f : Finset (Edge n)→ℚ), (∀Q,f Q=0∨f Q=1) →
      ∀ Q : Finset (Edge n), let c := coeff (fun T => rawScore P f K T ^ 2) Q
        (Q.card≤D ∨ c=0) ∧ ∃z : ℤ,c=z/(d:ℚ) ∧ |z|≤A := by
  obtain ⟨D,S,hs⟩ := squared_coefficient_palette P K
  obtain ⟨d,A,pd,enc⟩ := common_precision S
  exact ⟨D,d,A,pd,fun f hb Q => ⟨(hs f hb Q).1,enc _ (hs f hb Q).2⟩⟩

end MatchingPTAS.Resources
