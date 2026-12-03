import MatchingPTAS.WeightRouterPhysicalFinish
import MatchingPTAS.WeightOriginalFusedPreparation

namespace MatchingPTAS.WeightBlocks
open Finset Resources Resources.Serial
variable {n b v:ℕ}

theorem fused_raw_preparation (ids:n≤2^v) (table:List (Key b×List (Record n))) :
    fusedPreparation ids table=rawPreparation ids table:=by
  simp only [fusedPreparation,rawPreparation,edge_block,greedy_loop_eq]

namespace ReportArrays
variable {u:Packet b n} (a:ReportArrays u)

/-- A fit for every actual raw report in its supplied order, each
intermediate untagged edge array, the retained greedy prefix, and the
candidate-array bank. -/
theorem raw_preparation_fits (hb:1<b) (hn:0<n) (ids:n≤2^v) (G:GraphInput n)
    (A:Labeled n) (matching:AlwaysMatching A) (live:u∈(packets G b A).support)
    (B:ℕ) (width:∀x∈G.records,recordBound B x) :
    let T:=b*(b+Nat.log b n+1)
    let result:=fusedPreparation ids a.table
    (∃s:rawLists n (indexBits (b^b)) T,s.val.map (fun q=>q.val.map Subtype.val)=a.table.map Prod.snd) ∧
    result.result=a.candidateRows ids ∧ result.gates=a.preparationCost ids ∧
    (∃s:matchedRows n b,s.val.map Subtype.val=result.result) ∧
    (∀i:Fin b,
      let edges:=edgeBlock (sortKeys a.keys i) a.children
      edges.length≤T*n ∧ ∀seen tail,edges.reverse=seen++tail→(greedyLoop ids seen).result.length≤n):=by
  intro T result
  obtain ⟨raw,eq⟩:=a.raw_buffers hb hn G A matching live
  have prep:=(fused_raw_preparation ids a.table).trans (rfl:rawPreparation ids a.table=rawPreparation ids a.table)
  obtain ⟨out,cost⟩:=raw_preparation ids a
  have answer:result.result=a.candidateRows ids:=(congrArg WithGates.result prep).trans out
  have work:result.gates=a.preparationCost ids:=(congrArg WithGates.gates prep).trans cost
  obtain ⟨_,⟨c,cs⟩,_⟩:=a.allocated_buffers hb hn B G width A matching live ids
  refine ⟨⟨raw,eq⟩,answer,work,⟨c,cs.trans answer.symm⟩,?_⟩
  intro i
  rw [edge_block]
  constructor
  · rw [List.length_map];exact (a.tag_length i).trans (a.reports_length ▸ all_return_sizes A matching G u live hn hb)
  · intro seen tail h;exact greedy_register_edges ids seen

end ReportArrays
end MatchingPTAS.WeightBlocks
