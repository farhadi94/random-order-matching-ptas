import MatchingPTAS.PatternSurrogateMoments

/-! The estimated eligibility core keeps every isolated root for rules that
accept isolates. It loses at most twice the total score error in accepted
vertices and its complement has size at most twice the reference edge count. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open Finset LocalPatterns

theorem core_complement_bound (e : Fin m → Edge n) (z : Fin m → Bool) (r d : ℕ)
    (P : Polynomial ℚ) (rule : Fin n → Finset (Edge n) → ℚ) (iso : ∀ v, rule v ∅=1) :
    ((eligibleCore P r d (remaining e z) rule)ᶜ).card ≤ 2*m := by
  classical
  let H := remaining e z
  let C := eligibleCore P r d H rule
  have sub : Cᶜ ⊆ active e z := by
    intro v hv
    by_contra dead
    have eq := isolate_score v r ((1+2*d)^r*d) d P (rule v) (fun f hf fv => dead (ends_active hf fv))
    have exactAnswer : answer r d H v (rule v) = 1 := by
      change ((rule v (view (trim H d) v r) : ℚ) : ℝ) = 1
      rw [show rule v (view (trim H d) v r) = rule v ∅ from eq.2,iso]; norm_num
    have exactScore : score P r d H v (rule v)=1 := by unfold score; rw [eq.1,iso]; norm_num
    have mem : v ∈ C := by norm_num [C,eligibleCore,Eligibility.core, exactAnswer,exactScore]
    exact (Finset.mem_compl.mp hv) mem
  calc
    _ ≤ (active e z).card := Finset.card_le_card sub
    _ ≤ (coveredVertices (univ.image e)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ 2*(univ.image e).card := card_coveredVertices_le _
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using Finset.card_image_le (f:=e) (s:=univ))

theorem core_error_transfer (H : Finset (Edge n)) (r d : ℕ) (P : Polynomial ℚ)
    (rule : Fin n → Finset (Edge n) → ℚ) (binary : ∀ v Q, rule v Q=0 ∨ rule v Q=1)
    (η : ℝ) (he : ∑ v, |score P r d H v (rule v)-answer r d H v (rule v)| ≤ η) :
    let A := univ.filter (fun v => answer r d H v (rule v) = 1)
    let C := eligibleCore P r d H rule
    ((A \ C).card:ℝ) ≤ 2*η ∧ ∑ v, |score P r d H v (rule v)-Eligibility.indicator C v| ≤ 3*η := by
  classical
  intro A C
  have ident (v : Fin n) : Eligibility.indicator A v = answer r d H v (rule v) := by
    have ans : answer r d H v (rule v)=0 ∨ answer r d H v (rule v)=1 := by
      rcases binary v (view (trim H d) v r) with h|h <;> simp [answer,h]
    have mem : v ∈ A ↔ answer r d H v (rule v)=1 := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    rcases ans with h|h
    · have out : v ∉ A := fun hi => by have := mem.mp hi; linarith
      simp [Eligibility.indicator,out,h]
    · simp [Eligibility.indicator,mem.mpr h,h]
  apply Eligibility.transfer
  simpa only [ident] using he

end MatchingPTAS.EndpointSample
