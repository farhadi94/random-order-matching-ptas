import MatchingPTAS.SamplingOverflow
import Mathlib.Tactic

/-! # Union bounds after conditioning on different training histories

Failure events at different stages may involve the same future arrival clocks.
Summing their unconditional probabilities uses only the separate conditional
bounds at the corresponding stage starts.
-/
noncomputable section
namespace MatchingPTAS.Sampling
open Finset
variable {I H Ω : Type*} [DecidableEq H] [DecidableEq Ω]

/-- Different stages can use different transcript partitions of the same
finite physical sample space. No joint conditional law across stages is required. -/
theorem adaptive_history_union (stages : Finset I) (worlds : Finset Ω) (history : I → Ω → H)
    (bad : I → Finset Ω) (eps : I → ℝ) (sub : ∀ i ∈ stages, bad i ⊆ worlds)
    (bound : ∀ i ∈ stages, ∀ h ∈ worlds.image (history i),
      (((bad i).filter (fun ω => history i ω=h)).card:ℝ) ≤ eps i * ((worlds.filter (fun ω => history i ω=h)).card:ℝ)) :
    ((stages.biUnion bad).card:ℝ) ≤ (∑ i ∈ stages, eps i)*worlds.card := by
  classical
  have parts (W : Finset Ω) (f : Ω → H) (K : Finset H) (hk : ∀ w ∈ W, f w ∈ K) :
      ∑ h ∈ K, ((W.filter (fun w => f w=h)).card:ℝ) = W.card := by
    have hp := Finset.sum_fiberwise_of_maps_to hk (fun _ : Ω => (1:ℝ))
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using hp
  have per (i : I) (hi : i ∈ stages) : ((bad i).card:ℝ) ≤ eps i*worlds.card := by
    let K := worlds.image (history i)
    have H := Finset.sum_le_sum (s := K) (fun h hh => bound i hi h hh)
    rw [← Finset.mul_sum, parts worlds (history i) K (fun w hw => mem_image_of_mem _ hw),
      parts (bad i) (history i) K (fun w hw => mem_image_of_mem _ (sub i hi hw))] at H
    exact H
  have hsize : ((stages.biUnion bad).card:ℝ) ≤ ∑ i ∈ stages, ((bad i).card:ℝ) := by exact_mod_cast (Finset.card_biUnion_le : (stages.biUnion bad).card ≤ ∑ i ∈ stages,(bad i).card)
  exact hsize.trans ((Finset.sum_le_sum per).trans_eq ((Finset.sum_mul _ _ _).symm))

/-- The same public hash can be capped in memory. Its failure event is contained
in the union of its uncapped approximation and storage failure events. -/
theorem same_hash_union {E : Type*} [Fintype E] [DecidableEq E] (p : E → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (L : ℕ) (bad : (E → Bool) → Prop) [DecidablePred bad] (R T : ℝ)
    (rank : ((mean p (fun z => if bad z then 1 else 0):ℚ):ℝ) ≤ R)
    (space : ((mean p (fun z => if L ≤ acceptedCount z then 1 else 0):ℚ):ℝ) ≤ T) :
    ((mean p (fun z => if bad z ∨ L ≤ acceptedCount z then 1 else 0):ℚ):ℝ) ≤ R+T := by
  have add (f g : (E → Bool) → ℚ) : mean p (fun z => f z+g z) = mean p f+mean p g := by
    unfold mean; simp_rw [mul_add,Finset.sum_add_distrib]
  have h := mean_mono p hp (fun z => (show (if bad z ∨ L ≤ acceptedCount z then (1:ℚ) else 0) ≤
    (if bad z then 1 else 0) + (if L ≤ acceptedCount z then 1 else 0) by split_ifs <;> grind))
  rw [add] at h
  exact (show ((mean p (fun z => if bad z ∨ L ≤ acceptedCount z then 1 else 0):ℚ):ℝ) ≤ _ from (Rat.cast_le.mpr h)).trans (by push_cast; linarith)

end MatchingPTAS.Sampling
