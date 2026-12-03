import MatchingPTAS.SamplingNumericalBudget
import MatchingPTAS.ReferenceReady
import MatchingPTAS.EligibilityStage

/-! The rank comparison uses the true local eligibility mask. The sampled
degree-bounded core removes only a controlled number of its vertices. -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration LocalPatterns EndpointSample
variable {n m : ℕ}

def referenceAccount (P : Polynomial ℚ) (R d : ℕ) (H : Finset (Edge n))
    (rule : Fin n → Finset (Edge n) → ℚ) (E : Finset (Fin n)) (Q : Finset (Edge n)) (r : ℕ) (κ : ℚ) : RankBudget n where
  F := univ.filter (fun v => answer R d H v (rule v)=1)
  C := eligibleCore P R d H rule
  E := E
  score := fun v => score P R d H v (rule v)
  comparison := Q
  cap := 3/2
  tolerance := κ
  scoreError := 4*κ*r
  exceptionLoad := κ*r
  missingLoad := κ*r

/-- Initial statistical accuracy at most κr/3 suffices for all the later
deterministic score and eligibility inequalities. -/
theorem reference_account_bounds (P : Polynomial ℚ) (R d : ℕ) (edge : Fin m → Edge n) (z : Fin m → Bool)
    (rule : Fin n → Finset (Edge n) → ℚ) (E : Finset (Fin n)) (Q : Finset (Edge n)) (r : ℕ) (κ : ℚ)
    (positive : 0≤κ) (binary : ∀ v S,rule v S=0 ∨ rule v S=1) (isolates : ∀ v, rule v ∅=1)
    (U : ℝ) (sparse : (m:ℝ)≤U*r)
    (approx : ∑ v, |score P R d (remaining edge z) v (rule v)-answer R d (remaining edge z) v (rule v)|≤(κ:ℝ)*r/3) :
    let H := remaining edge z
    let a := referenceAccount P R d H rule E Q r κ
    a.C⊆a.F ∧ ((a.F \ a.C).card:ℚ)≤2*κ*r ∧ (a.Cᶜ.card:ℝ)≤(2*U)*r ∧
    (∑ v,|a.score v-eligible a.C v|)≤(κ:ℝ)*r ∧
    (∀ v,0≤a.score v) ∧ (∀ v,eligible a.C v≤2*a.score v) ∧
    (∀ v,((rootedSquare P R ((1+2*d)^R*d) rule v H:ℚ):ℝ)=a.score v) ∧
    scoreWeight a=stageWeight P R d H rule := by
  intro H a
  have result := core_error_transfer H R d P rule binary ((κ:ℝ)*r/3) approx
  have small : ((a.F \ a.C).card:ℝ)≤2*((κ:ℝ)*r/3) := result.1
  have fewer : (a.Cᶜ.card:ℝ)≤2*(m:ℝ) := by exact_mod_cast core_complement_bound edge z R d P rule isolates
  have kk : (0:ℝ)≤κ := by exact_mod_cast positive
  refine ⟨filter_subset _ _,?_,?_,?_,fun _=>sq_nonneg _,fun _=>Eligibility.indicator_le_score _ _ (fun _=>sq_nonneg _) _,?_,rfl⟩
  · exact_mod_cast (show ((a.F \ a.C).card:ℝ)≤2*(κ:ℝ)*r by linarith [mul_nonneg kk (Nat.cast_nonneg r : (0:ℝ)≤r)])
  · nlinarith
  · have h : (∑ v,|a.score v-eligible a.C v|)≤3*((κ:ℝ)*r/3) := result.2
    linarith
  · intro v
    change ((rawScore _ _ _ _ ^2:ℚ):ℝ)=_
    rw [Rat.cast_pow]; rfl

end MatchingPTAS.Acquisition
