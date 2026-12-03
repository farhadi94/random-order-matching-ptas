import MatchingPTAS.ResourceActualQuotas
import MatchingPTAS.ResourceActualScore
import MatchingPTAS.ResourceFrameGuard
import MatchingPTAS.SamplingDyadicScale

/-! # The predetermined geometric parameters used by the known-length code -/
namespace MatchingPTAS.Resources
open Concentration

structure Geometry where
  stages : ℕ
  exponent : ℕ
  base : ℚ
  ratio : ℚ
  sizeNumerator : ℚ
  initial : ℚ

def Geometry.degree (p : Geometry) (i : ℕ) := (p.base*p.ratio^(p.stages-i))^p.exponent
def Geometry.inverseRate (p : Geometry) (i : ℕ) := dyadicCutoff p.exponent (2*⌈p.degree i⌉₊)
def Geometry.fraction (p : Geometry) (i : ℕ) : ℚ := 1/(p.inverseRate i:ℚ)
def Geometry.size (p : Geometry) (i : ℕ) : ℚ := p.sizeNumerator/p.degree i
def Geometry.prefix (p : Geometry) (j : ℕ) : ℚ := ∑i∈Finset.range j,p.size i
def Geometry.limit (p : Geometry) (i : ℕ) : ℚ := p.fraction i*p.degree i/2

variable {n k cap b : ℕ}

def geometricCode (code : CopyCode n k cap b) (g : Fin k→Geometry) : CopyCode n k cap b :=
  {code with
    originalRate := fun j=>(g j).initial
    referenceRate := fun j=>(g j).fraction
    prefixRates := fun j i=>let spec:=g (code.group j);spec.prefix (min i spec.stages)
    degreeLimit := fun j=>(g (code.group j)).limit}

/-- All trained departures only request prefixes through their own final stage. -/
theorem geometric_prefix (code : CopyCode n k cap b) (g : Fin k→Geometry) (j : Fin k) (i : ℕ)
    (before : i≤(g (code.group j)).stages) :
    (geometricCode code g).prefixRates j i=(g (code.group j)).prefix i := by
  simp [geometricCode,min_eq_left before]

/-- The local callback evaluates a prescribed bounded-radius Boolean
price/eligibility test. The window rates and inverse-probability arithmetic
are determined by the fixed geometric parameters. -/
def configuredCode (code : CopyCode n k cap b) (g : Fin k→Geometry) (kern : Fin k→ScoreKernel)
    (root : Vector (Finset (Fin n)) b→Vector (Finset (Fin n)) k→Vector (Box (Record n) cap) k→
      Fin k→ℕ→List (Record n)→Fin n→Finset (Edge n)→Bool) : CopyCode n k cap b :=
  withScoring (geometricCode code g) (fun j i=>
    let spec:=g (code.group j)
    {kern j with a:=1, d:=spec.inverseRate i, candidate:=spec.fraction i, increment:=spec.size i}) root

noncomputable def geometricCopy (N width : ℕ) (groups : List (Fin k)) (code : CopyCode n k cap b)
    (g : Fin k→Geometry) (kern : Fin k→ScoreKernel)
    (root : Vector (Finset (Fin n)) b→Vector (Finset (Fin n)) k→Vector (Box (Record n) cap) k→
      Fin k→ℕ→List (Record n)→Fin n→Finset (Edge n)→Bool)
    (colors : PMF (Vector (Finset (Fin n)) b)) : OnePass n :=
  scheduledCopy N groups (fun j=>(g j).stages) (fun j=>(g j).initial) (fun j=>(g j).inverseRate)
    (configuredCode code g kern root) colors (frameGuard width)

end MatchingPTAS.Resources
