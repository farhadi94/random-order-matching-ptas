import MatchingPTAS.ResourceGuardParameters
import MatchingPTAS.ResourcePriceCallback
import MatchingPTAS.ResourceCommandGuard
import MatchingPTAS.ResourceKernelCertificate

/-! # End-to-end guard guarantee for the prescribed physical price program -/
namespace MatchingPTAS.Resources
variable {n k cap b : ℕ}

/-- Original record length, physical capacity, finite table data and public
geometric parameters are the only numerical premises. No trajectory
assumption about sampled scores, loads, or intermediate arrays remains. -/
theorem prescribed_guard_law (code : CopyCode n k cap b) (g : Fin k→Geometry) (ker : Fin k→ScoreKernel)
    (recipes : Fin k→TestRecipe k b) (units : Record n→ℕ)
    (s M H A C c D Λ : ℕ) (data : GeometryData g s M)
    (pΛ : 0<Λ) (ids : n≤2^Λ) (stage : ∀j,(g j).stages≤H*Λ)
    (buffers : cap≤A*n*Λ^C) (P : Fin k→Polynomial ℚ) (coef : Fin k→ℕ)
    (certs : ∀j, BoundedKernel (P j) (ker j).inner (ker j).common (coef j))
    (table : ∀j,0<(ker j).common ∧ (ker j).common≤2^c ∧ (ker j).support≤D ∧
      (ker j).support+1≤2^c ∧ coef j≤2^c)
    (lookup : ∀j (i : Fin ((ker j).support+1)),(ker j).polynomialValues[i.val]=(P j).eval (i.val:ℚ))
    (χ : PMF (Vector (Finset (Fin n)) b)) (I T : ℕ) (xs : List (Record n)) (edges : xs.length≤n^2) :
    let R:=guardExponent s M H (A+C+2) c D
    let cfg:=configuredCode code g ker (priceCallback recipes units)
    let ss:=CausalCommandPlan.program I T (fun j=>(g j).stages) (fun j=>(g j).initial) (fun j=>(g j).inverseRate)
    let guarded:=quotaMachine (copyProgram cfg χ (frameGuard (numericalWidth k H R Λ))) (drawPlan xs.length ss)
    let live:=quotaMachine (copyProgram cfg χ shapeGuard) (drawPlan xs.length ss)
    (guarded.read guarded.start xs).bind guarded.finish=(live.read live.start xs).bind live.finish := by
  intro R cfg ss x y
  obtain ⟨values,nums,counts,card⟩:=geometric_guard_inputs code g ker s M H (A+C+2) c D Λ data pΛ stage
    (cap_log cap n A C Λ pΛ ids buffers) coef table
    (fun j t pos v rows f=>certs j (ker j) t rows v f rfl rfl (lookup j) pos)
  have offers : xs.length≤2^(R*Λ) := by
    have h:=Nat.pow_le_pow_left ids 2
    rw [←pow_mul,Nat.mul_comm Λ 2] at h
    exact (edges.trans h).trans card
  exact physical_precision_law code g ker (priceCallback recipes units) R H Λ pΛ (fun j=>stage _)
    values nums χ ss xs (command_permitted g I T _ _ _ (fun j=>(stage j).trans counts)) offers

end MatchingPTAS.Resources
