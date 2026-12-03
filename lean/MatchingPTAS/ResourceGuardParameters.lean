import MatchingPTAS.ResourceGuardConstants

/-! # Uniform selection of the numerical guard with input-independent constants -/
namespace MatchingPTAS.Resources
variable {n k cap b : ℕ}

def guardExponent (s M H B C D : ℕ) :=
  let U:=coefficientExponent s M H
  2+H+C+U+(2*C+(B+U)*D)

/-- Translate a physical cap A*n*log(n)^C into the width of the table's
tuple counter. No bound on original physical weights is required here. -/
theorem cap_log (cap n A C Λ : ℕ) (positive : 0<Λ) (ids : n≤2^Λ) (lim : cap≤A*n*Λ^C) :
    cap+1≤2^((A+C+2)*Λ) := by
  have h:=Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self : Λ≤2^Λ) C
  have ar: A≤2^A := Nat.le_of_lt Nat.lt_two_pow_self
  have fit:=lim.trans (Nat.mul_le_mul (Nat.mul_le_mul ar ids) h)
  rw [←pow_mul,←pow_add,←pow_add] at fit
  have sz:=Nat.mul_le_mul_left A positive
  have ex : A+Λ+Λ*C+1≤(A+C+2)*Λ := by nlinarith
  have add : cap+1≤2^(A+Λ+Λ*C+1) := by
    rw [pow_succ]
    have : 0<2^(A+Λ+Λ*C) := by positivity
    omega
  exact add.trans (Nat.pow_le_pow_right (by decide) ex)

/-- Compress the fixed table palette and fixed geometric description into
the single exponent R used by the guard. The numerator premise is supplied
by common_table_certificate for each slot, uniformly over its predicates. -/
theorem geometric_guard_inputs (code : CopyCode n k cap b) (g : Fin k→Geometry) (ker : Fin k→ScoreKernel)
    (s M H B C D Λ : ℕ) (data : GeometryData g s M) (pΛ : 0<Λ) (stages : ∀j,(g j).stages≤H*Λ)
    (capWidth : cap+1≤2^(B*Λ)) (coef : Fin k→ℕ)
    (table : ∀j,0<(ker j).common ∧ (ker j).common≤2^C ∧ (ker j).support≤D ∧
      (ker j).support+1≤2^C ∧ coef j≤2^C)
    (calcBound : ∀j t,0<t → ∀(v : Fin n) (rows : List (Record n)) f,
      (physicalNumerator (ker j) t rows v f).natAbs≤
        ((ker j).support+1)*(rows.length+1)^(ker j).support*(coef j*t^(ker j).support)) :
    let R:=guardExponent s M H B C D
    let E:=2^(R*Λ)
    (∀j i,i<(g (code.group j)).stages → let x:=g (code.group j)
      0<(ker j).common ∧ (ker j).common≤E ∧ (x.size i).den≤E ∧ (x.size i).num.natAbs≤E ∧
      0<x.inverseRate i ∧ x.inverseRate i≤E) ∧
    (∀j i,i<(g (code.group j)).stages → ∀(v : Fin n) (rows : List (Record n)),rows.length≤cap →
      ∀f,(physicalNumerator (ker j) ((g (code.group j)).inverseRate i) rows v f).natAbs≤E) ∧
    H*Λ≤E ∧ 2^(2*Λ)≤E := by
  intro R E
  let U:=coefficientExponent s M H
  have one : C≤C*Λ := by simpa using Nat.mul_le_mul_left C pΛ
  have major (x : ℕ) (hx : x≤R) : 2^(x*Λ)≤E := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hx)
  have gu : 2^(U*Λ)≤E := major _ (by dsimp only [U,R,guardExponent];omega)
  have gc : 2^C≤E := (Nat.pow_le_pow_right (by decide : 0<2) one).trans (major _ (by dsimp only [R,guardExponent];omega))
  constructor
  · intro j i _
    obtain ⟨x,y,p,z⟩:=geometry_word g s M H Λ data pΛ stages (code.group j) i
    exact ⟨(table j).1,(table j).2.1.trans gc,y.trans gu,x.trans gu,p,z.trans gu⟩
  constructor
  · intro j i _ v rows fit f
    have geom:=geometry_word g s M H Λ data pΛ stages (code.group j) i
    have tab:=table j
    have raw:=calcBound j _ geom.2.2.1 v rows f
    have h:=score_bound_log tab.2.2.1 tab.2.2.2.1 ((Nat.add_le_add_right fit 1).trans capWidth) tab.2.2.2.2 geom.2.2.2
    have cc:=Nat.mul_le_mul_left (2*C) pΛ
    have z : 2*C+(B+U)*Λ*D≤R*Λ := calc
      _ ≤ (2*C+(B+U)*D)*Λ := by nlinarith only [cc]
      _ ≤ R*Λ := Nat.mul_le_mul_right Λ (by dsimp only [R,guardExponent,U];omega)
    exact raw.trans (h.trans (Nat.pow_le_pow_right (by decide) z))
  · exact ⟨(Nat.le_of_lt Nat.lt_two_pow_self).trans (major H (by dsimp only [R,guardExponent];omega)),
      major 2 (by dsimp only [R,guardExponent];omega)⟩

end MatchingPTAS.Resources
