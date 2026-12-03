import MatchingPTAS.ResourceSerialFilters

namespace MatchingPTAS.Resources.Serial

def uniqueEdges {n a} (ids : n≤2^a) : List (Edge n)→WithGates (List (Edge n))
  | []=>⟨[],0⟩
  | e::xs=>let rest:=uniqueEdges ids xs;let old:=checkEdge ids e rest.result
           ⟨if old.result then rest.result else e::rest.result,rest.gates+old.gates⟩

theorem unique_edges {n a} (ids : n≤2^a) (xs : List (Edge n)) :
    (uniqueEdges ids xs).result=xs.dedup ∧ (uniqueEdges ids xs).gates≤xs.length^2*(6*a) := by
  induction xs with
  | nil=>simp [uniqueEdges]
  | cons x xs ih=>
    let r:=uniqueEdges ids xs
    obtain ⟨eq,c⟩:=check_edge ids x r.result
    have e : r.result=xs.dedup:=ih.1
    rw [e] at eq c
    constructor
    · simp only [uniqueEdges,ih.1,eq]
      by_cases h:x∈xs
      · simp [h,List.dedup_cons_of_mem h]
      · simp [h,List.dedup_cons_of_notMem h]
    · change r.gates+(checkEdge ids x r.result).gates≤_
      have tc:(checkEdge ids x r.result).gates≤xs.length*(6*a):=by
        rw [e];exact c.trans (Nat.mul_le_mul_right _ (List.dedup_sublist xs).length_le)
      apply (Nat.add_le_add ih.2 tc).trans
      rw [List.length_cons];nlinarith only [Nat.zero_le (6*a),Nat.zero_le (xs.length*(6*a))]

end MatchingPTAS.Resources.Serial
