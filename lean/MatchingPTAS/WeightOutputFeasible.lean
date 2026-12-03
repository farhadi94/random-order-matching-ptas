import MatchingPTAS.WeightBlockProbability

/-! The arbitrary-weight machine always returns a feasible matching,
including on runs in the approximation failure event. -/
namespace MatchingPTAS.WeightBlocks
open Finset

theorem return_matching (h : 1<b) (u : Packet b n) : IsMatching (render h u) := by
  let S := offered h u.keys (lookup u)
  let ls := choices u.keys (lookup u)
  have member := (WeightDecoded.heaviest_spec (WeightDecoded.lower S) ls).1
  change render h u∈∅::ls at member
  obtain empty | offset := List.mem_cons.mp member
  · rw [empty];exact isMatching_empty
  · obtain ⟨i,_,eq⟩ := List.mem_map.mp offset
    rw [←eq]
    exact (WeightModel.matching_iff _).mp (WeightMerge.greedy_matching _ _)

theorem output_always_feasible (G : GraphInput n) (hb : 1<b) (A : Labeled n) :
    ∀M∈((machine b hb A).output G).support,Feasible G.edges M := by
  intro M hm
  rw [machine_output] at hm
  obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
  refine ⟨?_,return_matching hb u⟩
  intro e he
  obtain ⟨_,_,_,_,x,hx,id,_⟩ := physical_witness G hb A u hu e he
  exact id ▸ ((G.mem_records x).mp hx).1

end MatchingPTAS.WeightBlocks
