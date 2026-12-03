import MatchingPTAS.OuterCutPattern
import MatchingPTAS.ImprovementSeedTail

/-! The outer cut uses the same independent fair-bit law and disjoint
pattern tail as the local seed, applied to the actual support vertices. -/
namespace MatchingPTAS.OuterCut
open Finset Improvement Concentration
variable {n : ℕ}
noncomputable abbrev fair := fairBit
def agrees (s : Finset (Fin n)) (f side : Fin n → Bool) := ∀ v ∈ s, side v=f v
def hits (sets : Finset (Finset (Fin n))) (req : Finset (Fin n) → Fin n → Bool)
    (side : Fin n → Bool) := sets.filter (fun s => ∀ v ∈ s, side v=req s v)

theorem fair_cut_tail (S : Finset (Finset (Fin n))) (req : Finset (Fin n) → Fin n → Bool)
    (L : ℕ) (size : ∀ s ∈ S, s.card ≤ L)
    (sep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint s t)
    (active : (S.biUnion id).Nonempty) :
    productMean (fun _ => fair) (fun χ => if ((hits S req χ).card:ℝ) ≤ (1/2:ℝ)^L*S.card/2
      then 1 else 0) ≤ Real.exp (-((1/2:ℝ)^L)^2*S.card/(2*L)) := by
  have eq (χ : Fin n → Bool) : passCount S id req χ = ((hits S req χ).card:ℝ) := by
    unfold passCount indicator hits
    rw [← sum_filter]
    simp
  have h := isolation_lower S id req sep L size active
  dsimp only at h
  simp_rw [eq] at h
  simpa only [neg_mul] using h

end MatchingPTAS.OuterCut
