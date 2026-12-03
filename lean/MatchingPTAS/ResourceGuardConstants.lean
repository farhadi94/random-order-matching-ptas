import MatchingPTAS.ResourceNoPrecisionAbort

/-! # Public constants sufficient for zero precision aborts -/
namespace MatchingPTAS.Resources
variable {k : ℕ}

def coefficientExponent (s M H : ℕ) := s+s*(H+1)*M+1

theorem geometry_word (g : Fin k→Geometry) (s M H Λ : ℕ) (data : GeometryData g s M)
    (pΛ : 0<Λ) (stages : ∀j,(g j).stages≤H*Λ) (j : Fin k) (i : ℕ) :
    let K:=coefficientExponent s M H
    ((g j).size i).num.natAbs≤2^(K*Λ) ∧ ((g j).size i).den≤2^(K*Λ) ∧
      0<(g j).inverseRate i ∧ (g j).inverseRate i≤2^(K*Λ) := by
  intro K
  have t:=geometry_registers (g j) (data.base j) (data.ratio j) (data.numerator j) s
    (data.baseEq j) (data.ratioEq j) (data.numeratorEq j) (data.orderPos j)
    (data.baseSize j) (data.ratioSize j) (data.numeratorSize j) i
  have sz := canonical_ratio _ t.2.1
  rw [←t.1] at sz
  let L:=s*((g j).stages+1)*(g j).exponent
  have sa : (g j).stages+1≤(H+1)*Λ := by nlinarith [stages j]
  have v:=Nat.mul_le_mul (Nat.mul_le_mul_left s sa) (data.orderSize j)
  have grow : L≤s*(H+1)*M*Λ := by dsimp [L];nlinarith only [v]
  have a : s≤s*Λ := by simpa using Nat.mul_le_mul_left s pΛ
  have sx : s+L≤K*Λ := by dsimp [K,coefficientExponent];nlinarith
  have tx : L+1≤K*Λ := by dsimp [K,coefficientExponent];nlinarith
  exact ⟨sz.1.trans (Nat.pow_le_pow_right (by decide) sx),sz.2.trans (Nat.pow_le_pow_right (by decide) sx),
    t.2.2.1,t.2.2.2.trans (Nat.pow_le_pow_right (by decide) tx)⟩

/-- A fixed table (or finite library of such tables) has C,A independent
of the graph. The same C gives the exact represented coefficients as in
driver_counter. The numerator polynomial bound is uniform in the rule,
physical records, current phase, and all public bits. -/
theorem polynomial_table (P : Polynomial ℚ) (K : ℕ) : ∃C A : ℕ,0<C ∧
    ∀ {n} (g : ScoreKernel),g.inner=K → g.common=C →
      (∀j : Fin (g.support+1),g.polynomialValues[j.val]=P.eval (j.val:ℚ)) →
      ∀ {t m R M L U c : ℕ},0<t → g.support≤R → g.support+1≤2^c → m+1≤2^(M*L) → A≤2^c → t≤2^(U*L) →
      ∀ (v : Fin n) (rows : List (Record n)), rows.length≤m → ∀f,
        (physicalNumerator g t rows v f).natAbs≤2^(2*c+(M+U)*L*R) := by
  obtain ⟨C,A,p,all⟩:=physical_numerator_bound P K
  refine ⟨C,A,p,?_⟩
  intro n g kEq cEq lookup t m R M L U c pos small supp size coef rate v rows fit f
  have a:=all g t rows v f kEq cEq lookup pos
  apply a.trans
  apply score_bound_log small supp _ coef rate
  exact (Nat.add_le_add_right fit 1).trans size

end MatchingPTAS.Resources
