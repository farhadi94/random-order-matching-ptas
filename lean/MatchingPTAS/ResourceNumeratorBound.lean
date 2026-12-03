import MatchingPTAS.ResourceScoreGrid

/-! # A uniform numerator bound for the physical integer table cursor -/
namespace MatchingPTAS.Resources
open LocalPatterns

theorem physical_numerator_bound (P : Polynomial ℚ) (K : ℕ) :
    ∃C A : ℕ,0<C ∧ ∀ {n} (g : ScoreKernel) (t : ℕ) (rows : List (Record n)) (v : Fin n)
      (answer : Finset (Edge n)→Bool),g.inner=K → g.common=C →
      (∀j : Fin (g.support+1),g.polynomialValues[j.val]=P.eval (j.val:ℚ)) → 0<t →
      (physicalNumerator g t rows v answer).natAbs ≤
        (g.support+1)*(rows.length+1)^g.support*(A*t^g.support) := by
  obtain ⟨_,C,A,pC,hC⟩:=squared_coefficient_precision P K
  refine ⟨C,A,pC,?_⟩
  intro n g t rows v answer ik ck tab pt
  let f:=fun Q=>if answer Q then (1:ℚ) else 0
  let L:=readView (rows.map Record.edge).dedup v g.radius
  let pol:=fun j=>if h : j<g.support+1 then g.polynomialValues[j] else 0
  let co:=coeff (fun T=>rawScore P f K T^2)
  have eq := stageCounter_agrees L.get (tableCoeff pol f K) co g.support C 1 t
    (fun T hs=>tableCoeff_correct P g.support K pol
      (fun j hj=>by simpa [pol,hj,Nat.lt_succ_of_le hj] using tab ⟨j,Nat.lt_succ_of_le hj⟩) f hs)
  have num : physicalNumerator g t rows v answer=stageCounter L.get co g.support C 1 t := by
    change stageCounter L.get (tableCoeff pol f g.inner) g.support g.common 1 t=_
    rw [ik,ck,eq]
  have h:=stageCounter_bound (D:=g.support) (a:=1) (d:=t) L.get co pC pt
    (fun S=>(hC f (fun q=>by dsimp [f];split <;> simp) S).2)
  have len : L.length≤rows.length := (List.length_filter_le _ _).trans (by
    have sub:=List.dedup_sublist (rows.map Record.edge)
    simpa using sub.length_le)
  have c : (stageCounter L.get co g.support C 1 t).natAbs≤(g.support+1)*(L.length+1)^g.support*(A*t^g.support) := by
    rw [←Int.natCast_natAbs] at h
    have hh : ((stageCounter L.get co g.support C 1 t).natAbs:ℤ) ≤
        (((g.support+1)*(L.length+1)^g.support*(A*t^g.support):ℕ):ℤ) := by
      push_cast
      convert h using 1 <;> push_cast <;> ring
    exact_mod_cast hh
  rw [num]
  exact c.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) _)))

/-- Quantified polynomial numerator for the full public table palette. -/
theorem score_bound_log {D M U C Λ d A t m : ℕ} (degree : d≤D) (support : d+1≤2^C)
    (slots : m+1≤2^(M*Λ)) (weight : A≤2^C) (rate : t≤2^(U*Λ)) :
    (d+1)*(m+1)^d*(A*t^d) ≤ 2^(2*C+(M+U)*Λ*D) := by
  apply (Nat.mul_le_mul (Nat.mul_le_mul support (Nat.pow_le_pow_left slots d))
    (Nat.mul_le_mul weight (Nat.pow_le_pow_left rate d))).trans
  simp only [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h:=Nat.mul_le_mul_left ((M+U)*Λ) degree
  nlinarith only [h]

end MatchingPTAS.Resources
