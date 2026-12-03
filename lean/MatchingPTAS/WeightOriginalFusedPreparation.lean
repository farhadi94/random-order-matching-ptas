import MatchingPTAS.WeightRouterEOFMeasured

namespace MatchingPTAS.WeightBlocks
open Finset Resources Resources.Serial
variable {n b v:ℕ}

def edgeBlock (keys:List (Key b)) (rows:Key b→List (Record n)) :=
  keys.flatMap (fun k=>(rows k).map Record.edge)

theorem edge_block (keys:List (Key b)) (rows:Key b→List (Record n)) :
    edgeBlock keys rows = (keys.flatMap (fun k=>keyTags k (rows k))).map Prod.fst:=by
  simp only [edgeBlock,List.map_flatMap,keyTags,List.map_map,Function.comp_def]

/-- The greedy pass reads edge identifiers directly in the sorted key
order. No signed band exponent travels with an individual candidate edge. -/
noncomputable def fusedPreparation (ids:n≤2^v) (table:List (Key b×List (Record n))) :=
  let keys:=table.map Prod.fst
  let collect:=fun i:Fin b=>
    let order:=keyOrder keys i
    let hits:=order.result.map (fun k=>lookupKey k table)
    let edges:=edgeBlock order.result (fun k=>(lookupKey k table).result.getD [])
    let matched:=greedyLoop ids edges.reverse
    (⟨matched.result,order.gates+((hits.map WithGates.gates).sum+matched.gates)⟩:WithGates (List (Edge n)))
  let outputs:=(univ:Finset (Fin b)).toList.map collect
  (⟨[]::outputs.map WithGates.result,(keys.map (fun k=>(lookupKey k table).gates)).sum+(outputs.map WithGates.gates).sum⟩:
    WithGates (List (List (Edge n))))

end MatchingPTAS.WeightBlocks
