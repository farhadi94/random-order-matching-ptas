import MatchingPTAS.CausalOuterLottery
import MatchingPTAS.EligibilityFreshCut
import MatchingPTAS.PriceRoundBounds

/-! Convert the physical outer censor's count of removed vertices directly
to the prerequisites for a fresh local seed tape and cut. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset PriceRound Improvement EligibilityStability LocalPatterns

theorem closed_degree {n : ℕ} (H : Finset (Edge n)) (v : Fin n) :
    (closedNeighborhood H v).card≤(incident H v).card+1 := by
  classical
  let opp:=fun e : Edge n=>if e.lo=v then e.hi else e.lo
  let S:=(incident H v).image opp
  have sub : closedNeighborhood H v⊆insert v S := by
    intro u near
    rcases mem_closedNeighborhood.mp near with rfl | ⟨e,he,hv,hu⟩
    · exact mem_insert_self _ _
    by_cases same : u=v
    · exact same ▸ mem_insert_self _ _
    have yes : e∈incident H v:=mem_filter.mpr ⟨he,hv⟩
    apply mem_insert_of_mem
    apply mem_image.mpr
    refine ⟨e,yes,?_⟩
    rcases hv with vl|vr
    · rw [show opp e=e.hi from if_pos vl.symm]
      exact (hu.resolve_left (fun h=>same (h.trans vl.symm))).symm
    · have ne : e.lo≠v:=fun eq=>e.lt.ne (eq.trans vr)
      rw [show opp e=e.lo from if_neg ne]
      exact (hu.resolve_right (fun h=>same (h.trans vr.symm))).symm
  have count := (card_le_card sub).trans (card_insert_le v S)
  exact count.trans (Nat.add_le_add_right card_image_le 1)

theorem censor_seed_inputs {n : ℕ} (H D : Finset (Edge n)) (d W : ℕ) (w : Edge n → ℕ)
    (weightBound : ∀e∈H,w e≤W) :
    let B:=trim (clear (coveredVertices D) H) d
    B⊆H ∧ (∀v,(closedNeighborhood B v).card≤d+1) ∧
      opt H w≤opt B w+W*((removed H D d).card:ℝ) := by
  intro B
  refine ⟨(filter_subset ..).trans (filter_subset ..),fun v=>(closed_degree B v).trans
    (Nat.add_le_add_right (trim_degree _ _ _) 1),?_⟩
  apply opt_change H B (removed H D d) w W weightBound
  intro e he hl hh
  change e∈trim (clear (coveredVertices D) H) d
  rw [fresh_trim_eq]
  exact mem_filter.mpr ⟨he,hl,hh⟩

end MatchingPTAS.CausalCall
