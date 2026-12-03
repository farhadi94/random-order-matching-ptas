import MatchingPTAS.SamplingDesign
import MatchingPTAS.ResourceGeometricCopy

/-! The same public degree, sampling fraction, and increment appear in the
training argument and in each implemented window. -/
noncomputable section
namespace MatchingPTAS.Acquisition.Design
open Resources Concentration Finset

def physicalGeometry (g : Design) (n : ℕ) (mark : ℚ) : Geometry :=
  ⟨g.stages n,g.par.exponent,g.B,g.rho,g.A,mark⟩

theorem physical_degree (g : Design) (n : ℕ) (mark : ℚ) (i : ℕ) :
    (g.physicalGeometry n mark).degree i=g.degree n i := by
  simp [physicalGeometry,Geometry.degree,degree,horizonDegree]

theorem physical_inverse (g : Design) (n : ℕ) (mark : ℚ) (i : ℕ) :
    (g.physicalGeometry n mark).inverseRate i=dyadicCutoff g.par.exponent (g.level n i) := by
  simp [Geometry.inverseRate,physical_degree,physicalGeometry,level,degreeBound,Geometry.degree,degree,horizonDegree]

theorem physical_size (g : Design) (n : ℕ) (mark : ℚ) (i : ℕ) (hi : i≤g.stages n)
    (base : 1≤g.B) (ratio : 1<g.rho) (exponent : 0<g.par.exponent) :
    (g.physicalGeometry n mark).size i=g.size n i := by
  have geo:=g.geometry n base ratio exponent
  have dg (j) : 0<g.degree n j:=zero_lt_one.trans_le (geo.1 j)
  have identity : g.degree n i * g.ratio^i=g.degree n 0 := by
    induction i with
    | zero=>simp
    | succ i ih=>
      rw [←ih (by omega),geo.2.1 i (by omega),pow_succ]
      ring
  change g.A/(g.physicalGeometry n mark).degree i=physicalSize g.A (g.degree n 0) g.ratio i
  rw [physical_degree]
  unfold physicalSize
  field_simp [ne_of_gt (dg i),ne_of_gt (dg 0)]
  linear_combination g.A*identity.symm

end MatchingPTAS.Acquisition.Design
