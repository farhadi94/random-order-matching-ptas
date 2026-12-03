import MatchingPTAS.SamplingAcquisitionSets
import MatchingPTAS.SamplingDriverObservation
import MatchingPTAS.SamplingDegreeRemoval

/-! # Size of the actual degree-trigger departure set -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LoadTransfer
variable {n : ℕ}

theorem degree_departure_cost (cfg : Config n) (b : ℕ → Batch n) (N : ℕ)
    (G : ℕ → Finset (Edge n)) (C E : Finset (Fin n)) (D : ℕ → ℝ)
    (nonneg : ∀ i, 0 ≤ cfg.size i) (B T K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K/4-B)
    (normal : ∀ v ∉ E, load N G (fun j => (cfg.size j:ℝ)) (eligible C) v ≤ B)
    (err : ∑ v ∈ E, load N G (fun j => (cfg.size j:ℝ)) (eligible C) v ≤ T)
    (scale : ∀ i < N, K ≤ (cfg.size i:ℝ)*D i)
    (large : ∀ v ∈ degreeDepartures cfg b N C, v ∉ E →
      D (exit cfg b N v)/4 ≤ neighborLoad (G (exit cfg b N v)) (fun _ => 1) v) :
    ((degreeDepartures cfg b N C).card:ℝ)*(K/4-B) ≤ Cᶜ.card*B+T+E.card*(K/4-B) := by
  classical
  let X := degreeDepartures cfg b N C
  let a j := (cfg.size j:ℝ)
  have ha (i : ℕ) : 0 ≤ a i := by dsimp [a]; exact_mod_cast nonneg i
  have sub : X \ E ⊆ C := fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).1
  have valid : ∀ v ∈ X \ E, exit cfg b N v<N := fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).2.1
  have pos (v : Fin n) (j : ℕ) : 0 ≤ a j*neighborLoad (G j) (eligible C) v :=
    mul_nonneg (ha j) (neighborLoad_nonneg _ _ (fun w => by unfold eligible; split <;> norm_num) v)
  have pay (v : Fin n) (hv : v ∈ X \ E) : K/4-B ≤ a (exit cfg b N v)*neighborLoad (G (exit cfg b N v)) (eligible Cᶜ) v := by
    have hr := mem_sdiff.mp hv
    have one := Finset.single_le_sum (s := range N) (a := exit cfg b N v) (fun j _ => pos v j) (mem_range.mpr (valid v hv))
    exact degree_removal_payment _ _ _ _ _ _ _ (ha _) (large v hr.1 hr.2) (scale _ (valid v hv)) (one.trans (normal v hr.2))
  have charged := charge_removals N G a ha C Cᶜ (X \ E) sub (exit cfg b N) valid (K/4-B) pay
  have ub := outside_load_cap N G a ha C Cᶜ E B T hB normal err
  have counts : ((X \ E).card:ℝ) + (X ∩ E).card = X.card := by exact_mod_cast Finset.card_sdiff_add_card_inter X E
  have small : ((X ∩ E).card:ℝ) ≤ E.card := by exact_mod_cast (Finset.card_le_card (Finset.inter_subset_right : X∩E ⊆ E))
  change (X.card:ℝ)*(K/4-B) ≤ _
  nlinarith [mul_le_mul_of_nonneg_right small hK,congrArg (fun t : ℝ => t*(K/4-B)) counts]

/-- A final degree-trigger flag really was caused by the sampled original-edge
count at the recorded departure stage. Other removals cannot change it later. -/
theorem departure_degree_witness (cfg : Config n) (b : ℕ → Batch n) (N : ℕ) (v : Fin n) (C : Finset (Fin n))
    (hv : v ∈ degreeDepartures cfg b N C) (simple : ∀ i, (b i).third.Nodup) :
    let i := exit cfg b N v
    i < N ∧ cfg.degreeLimit i < ((LocalPatterns.incident (internalEdges (b i).third.toFinset (postLoad cfg i (run cfg b i) (b i))) v).card:ℚ) := by
  let i := exit cfg b N v
  obtain ⟨_,small,flag⟩ := mem_filter.mp hv
  have hi : i < N := small
  have live : v ∈ active (run cfg b i) i := by
    rw [active_at cfg b i N hi.le]; exact mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  have atStart : exit cfg b i v=i := (mem_filter.mp live).2
  have left : v ∉ active (run cfg b (i+1)) (i+1) := by
    rw [active_at cfg b (i+1) N hi]; intro h
    have h' : i+1 ≤ i := (mem_filter.mp h).2; omega
  have gone : exit cfg b (i+1) v=i := by
    rw [next_stamp]; split
    · exfalso; apply left; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      change exit cfg b (i+1) v=i+1; rw [next_stamp,if_pos (by assumption)]
    · exact atStart
  have same := stopped_cause_fixed cfg b (i+1) N hi v (by rw [gone]; omega)
  have rt := failure_trigger cfg b i v atStart gone
  rcases rt with load | degree
  · exfalso; rw [same,load.2] at flag; contradiction
  · exact ⟨hi,by simpa only [degree_observed _ _ _ (simple i)] using degree.1⟩

end MatchingPTAS.SamplingDriver
