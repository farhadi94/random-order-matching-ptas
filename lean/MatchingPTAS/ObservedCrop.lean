import MatchingPTAS.ObservedStage
import MatchingPTAS.SamplingCropBudget
import MatchingPTAS.SamplingEventCount

/-! Cropping preserves the realized estimate and its true target at every
vertex outside a fixed exceptional set. Thus the only price for lifting a
joint tail bound to the full graph is the total weight of that set. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns
variable {n m : ℕ}

def observedError (H J : Finset (Edge n)) (code : Edge n ↪ Fin m) (R K : ℕ)
    (f : Fin n → Finset (Edge n) → ℚ) (a b u : ℚ) (v : Fin n) (z : Fin m → Option Bool) : Bool :=
  decide (u ≤ |observedNeighborEstimate (stageReference H code z) (stageCandidate J code z) v R K f a b -
    ∑ e ∈ incident J v, f (opposite e v) H|)

theorem crop_error_eq (H J : Finset (Edge n)) (X Y : Finset (Fin n))
    (code : Edge n ↪ Fin m) (R K : ℕ) (f : Fin n → Finset (Edge n) → ℚ)
    (loc : ∀ v T, f v (view T v R)=f v T) (a b u : ℚ) (v : Fin n)
    (safe : v ∉ cropExceptions H J X Y R) (z : Fin m → Option Bool) :
    observedError (crop H X) (crop J Y) code R K f a b u v z = observedError H J code R K f a b u v z := by
  classical
  let T := stageReference H code z
  let B := stageCandidate J code z
  have ref : stageReference (crop H X) code z = crop T X := by ext e; simp [T,stageReference,crop,and_assoc,and_comm,and_left_comm]
  have cand : stageCandidate (crop J Y) code z = crop B Y := by ext e; simp [B,stageCandidate,crop,and_assoc,and_comm,and_left_comm]
  have target := crop_neighborSum H J X Y R H J (by rfl) (by rfl) v safe f
  simp only [neighborSum,loc] at target
  unfold observedError
  rw [ref,cand,target]
  unfold observedNeighborEstimate
  rw [crop_neighborSum H J X Y R T B (Finset.filter_subset _ _) (Finset.filter_subset _ _) v safe]

theorem crop_error_tail (H J : Finset (Edge n)) (X Y : Finset (Fin n))
    (code : Edge n ↪ Fin m) (R K : ℕ) (f : Fin n → Finset (Edge n) → ℚ)
    (loc : ∀ v T, f v (view T v R)=f v T) (a b u : ℚ) (w : Fin n → ℝ) (hw : ∀ v,0≤w v)
    (μ : Fin m → PMF (Option Bool)) (x : ℝ) :
    productMean μ (fun z => if x + ∑ v ∈ cropExceptions H J X Y R, w v ≤
        eventWeight w (observedError H J code R K f a b u) z then 1 else 0) ≤
    productMean μ (fun z => if x ≤ eventWeight w (observedError (crop H X) (crop J Y) code R K f a b u) z then 1 else 0) := by
  classical
  let S := cropExceptions H J X Y R
  let bad := observedError H J code R K f a b u
  let trimmed := observedError (crop H X) (crop J Y) code R K f a b u
  apply product_mono
  intro z
  have pt (v : Fin n) : w v*(if bad v z then (1:ℝ) else 0) ≤
      w v*(if trimmed v z then 1 else 0)+(if v∈S then w v else 0) := by
    by_cases h : v∈S
    · cases bad v z <;> cases trimmed v z <;> simp [h,hw]
    · have same := crop_error_eq H J X Y code R K f loc a b u v h z
      change trimmed v z = bad v z at same
      simp [h,same]
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => pt v)
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at all
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter] at all
  change (if x+∑ v∈S,w v ≤ eventWeight w bad z then (1:ℝ) else 0) ≤
    if x ≤ eventWeight w trimmed z then 1 else 0
  change eventWeight w bad z ≤ eventWeight w trimmed z + ∑ v∈S,w v at all
  split_ifs <;> try norm_num
  linarith

end MatchingPTAS.Concentration
