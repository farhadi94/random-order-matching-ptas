import MatchingPTAS.ResourceKernelCertificate

/-! # Temporary integers inside an actual physical estimator
A final value bound does not bound signed partial sums by itself. At *every*
tuple position the term bound follows from the finite coefficient palette,
for the same arbitrary common denominator that the public kernel uses. -/
namespace MatchingPTAS.Resources
open LocalPatterns

theorem term_palette (P : Polynomial ℚ) (K C : ℕ) :
    ∃A : ℕ,∀{n D : ℕ} (pol : ℕ→ℚ) (answer : Finset (Edge n)→Bool)
      (tab : ∀j≤D,pol j=P.eval (j:ℚ)) (S : Finset (Edge n)) (size : S.card≤D),
      (encoded C (tableCoeff pol (fun Q=>if answer Q then 1 else 0) K S)).natAbs≤A := by
  classical
  obtain ⟨_,palette,small⟩:=squared_coefficient_palette P K
  let magnitude:=fun q : ℚ=>(encoded C q).natAbs
  refine ⟨palette.sup magnitude,?_⟩
  intro n D pol answer tab S size
  rw [tableCoeff_correct P D K pol tab _ size]
  exact Finset.le_sup (f:=magnitude) (small _ (fun T=>by cases answer T <;> simp) S).2

/-- The register width is sufficient both before and after every completed
term addition. The subset of already processed cursor positions is arbitrary. -/
theorem physical_partial (P : Polynomial ℚ) (K C : ℕ) :
    ∃A : ℕ,∀{n D m t j : ℕ} (pol : ℕ→ℚ) (answer : Finset (Edge n)→Bool)
      (tab : ∀a≤D,pol a=P.eval (a:ℚ)) (labels : Fin m→Edge n)
      (stage : j≤D) (pt : 1≤t) (done : Finset (Fin (m^j))),
      let physicalTerm:=fun code : Fin (m^j)=>
        let xs:=finFunctionFinEquiv.symm code
        if StrictMono xs then
          numerator 1 t D j (encoded C (tableCoeff pol (fun Q=>if answer Q then 1 else 0) K ((tupleSet xs).image labels)))
        else 0
      ((∑code∈done,physicalTerm code).natAbs≤done.card*(A*t^D)) ∧
        done.card≤(m+1)^D := by
  classical
  obtain ⟨A,uniform⟩:=term_palette P K C
  refine ⟨A,?_⟩
  intro n D m t j pol answer tab labels stage pt done term
  have each (code : Fin (m^j)) : |term code|≤((A*t^D:ℕ):ℤ) := by
    dsimp only [term]
    split
    · rename_i sorted
      have size : ((tupleSet (finFunctionFinEquiv.symm code)).image labels).card≤D :=
        Finset.card_image_le.trans ((Finset.card_image_le.trans_eq (by simp)).trans stage)
      have b:=uniform pol answer tab _ size
      have B : |encoded C (tableCoeff pol (fun Q=>if answer Q then 1 else 0) K ((tupleSet (finFunctionFinEquiv.symm code)).image labels))|≤(A:ℤ) := by
        rw [←Int.natCast_natAbs];exact_mod_cast b
      push_cast
      exact (numerator_abs pt stage _).trans (mul_le_mul_of_nonneg_right B (by positivity))
    · positivity
  constructor
  · have all : |∑code∈done,term code|≤((done.card*(A*t^D):ℕ):ℤ) := by
      calc
        _≤∑code∈done,|term code|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑_∈done,((A*t^D:ℕ):ℤ):=Finset.sum_le_sum (fun i _=>each i)
        _=_:=by simp
    rw [←Int.natCast_natAbs] at all;exact_mod_cast all
  · have sz : done.card≤m^j:=by simpa using Finset.card_le_univ done
    exact sz.trans ((Nat.pow_le_pow_left (by omega : m≤m+1) j).trans (Nat.pow_le_pow_right (by omega) stage))

end MatchingPTAS.Resources
