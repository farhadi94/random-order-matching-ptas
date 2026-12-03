import MatchingPTAS.WeightSerialCandidateScore
import MatchingPTAS.WeightOutputFeasible

/-! The final comparison of the offset matchings returns exactly the
matching selected by the weighted stream algorithm, including ties. -/
namespace MatchingPTAS.WeightBlocks
open Finset Resources Resources.Serial

theorem candidate_count {n b : ℕ} (u : Packet b n) : (choices u.keys (lookup u)).length=b:=by simp [choices]

theorem candidate_card {n b : ℕ} (u : Packet b n) (E : Finset (Edge n))
    (member : E∈∅::choices u.keys (lookup u)) : E.card≤n:=by
  rcases List.mem_cons.mp member with rfl|h
  · simp
  · obtain ⟨i,_,eq⟩:=List.mem_map.mp h
    rw [←eq]
    exact matching_card_vertices ((WeightModel.matching_iff _).mp (WeightMerge.greedy_matching _ _))

theorem render_circuit {n b v w : ℕ} (ids : n≤2^v) (hb : 1<b) (pw : 1<2^w) (u : Packet b n)
    (offers : List (Record n)) (materialized : offers.toFinset=offered hb u.keys (lookup u))
    (encode : Record n→WithGates (Word w×Word w)) (cost : ℕ)
    (valid : ∀r∈offers,let z:=encode r
      labelValue z.result=r.weight ∧ 0<val z.result.2 ∧ z.gates≤cost)
    (rows : ∀E : Finset (Edge n),EnumRows E) :
    let ls:=∅::choices u.keys (lookup u)
    let score:=fun E=>scoreCandidate ids encode offers (rows E).rows
    let result:=selectBest score ls
    let width:=1+n*(w+1)
    let lookupCost:=offers.length*(6*v+1+cost+(20*w+6)*(w+w)+1+8*w)
    let scoreCost:=n*(lookupCost+(15*w+5)*width)
    result.result.getD ∅=render hb u ∧ result.gates≤(b+1)*(2*scoreCost+(20*width+6)*(width+width)) := by
  intro ls score result width lookupCost scoreCost
  let weightE:=weight (WeightDecoded.lower (offered hb u.keys (lookup u)))
  have each (E) (isIn:E∈ls) :
      let z:=score E
      z.result.value=weightE E ∧ 0<val z.result.den ∧ z.result.width≤width ∧ z.gates≤scoreCost:=by
    intro z
    obtain ⟨exactValue,positive,reg,gates⟩:=score_candidate ids pw encode offers cost valid E (rows E)
    have size:=candidate_card u E isIn
    have bound : 1+E.card*(w+1)≤width:=Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _
    rw [materialized] at exactValue
    exact ⟨exactValue,positive,reg.le.trans bound,gates.trans
      (Nat.mul_le_mul size (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _))⟩
  obtain ⟨same,work⟩:=select_best score weightE width scoreCost ls each
  refine ⟨congrArg (fun z=>z.getD ∅) same,?_⟩
  simpa only [ls,List.length_cons,candidate_count] using work

end MatchingPTAS.WeightBlocks
