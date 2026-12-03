import MatchingPTAS.WeightSerialLower
import MatchingPTAS.ResourceSerialEnumerate
import MatchingPTAS.WeightSerialWinner

/-! Physical scoring of a merged candidate matching. Each edge uses the
largest offered lower label across offsets. Summing unreduced fractions
uses at most one label-width word per contributing edge in the numerator
and denominator. -/
namespace MatchingPTAS.WeightBlocks
open Finset Resources.Serial
variable {n v w : ℕ}

def scoreCandidate (ids : n≤2^v) (bits : Record n→WithGates (Word w×Word w)) (offers : List (Record n))
    (edges : List (Edge n)) : WithGates Fraction :=
  let labels:=edges.map (fun e=>lowerScan ids e bits offers)
  let total:=sumWeights (labels.map WithGates.result) zeroRatio 0
  ⟨total.result,(labels.map WithGates.gates).sum+total.gates⟩

theorem score_candidate (ids : n≤2^v) (pw : 1<2^w) (bits : Record n→WithGates (Word w×Word w))
    (offers : List (Record n)) (cost : ℕ)
    (valid : ∀r∈offers,let z:=bits r
      labelValue z.result=r.weight ∧ 0<val z.result.2 ∧ z.gates≤cost)
    (E : Finset (Edge n)) (es : EnumRows E) :
    let h:=E.card
    let seek:=offers.length*(6*v+1+cost+(20*w+6)*(w+w)+1+8*w)
    let width:=1+h*(w+1)
    let run:=scoreCandidate ids bits offers es.rows
    run.result.value=weight (WeightDecoded.lower offers.toFinset) E ∧ 0<val run.result.den ∧
      run.result.width=width ∧ run.gates≤h*(seek+(15*w+5)*width) := by
  intro h seek width run
  let get:=fun e=>lowerScan ids e bits offers
  let labels:=es.rows.map get
  let nums:=labels.map WithGates.result
  let total:=sumWeights nums zeroRatio 0
  have price (e):=(lower_scan ids pw e bits offers cost valid)
  have pos (p) (hp:p∈nums) : 0<val p.2:=by
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hp
    obtain ⟨e,_,rfl⟩:=List.mem_map.mp hz
    exact (price e).2.1
  obtain ⟨sum,reg,work⟩:=sum_weights nums zeroRatio 0 (by decide) pos
  have len : nums.length=h:=by simp [nums,labels,h,es.len]
  have digits : total.result.width=width:=by
    change (sumWeights nums zeroRatio 0).result.width=1+h*(w+1)
    rw [reg,len];rfl
  have weights : (nums.map labelValue).sum=weight (WeightDecoded.lower offers.toFinset) E:=by
    have eq : nums.map labelValue=es.rows.map (WeightDecoded.lower offers.toFinset):=by
      simp only [nums,labels,List.map_map]
      apply List.map_congr_left
      intro e _
      exact (price e).1
    rw [eq];exact ((es.perm.map _).sum_eq).trans (Finset.sum_map_toList ..)
  have tally : (labels.map WithGates.gates).sum≤h*seek:=by
    apply (List.sum_le_card_nsmul _ _ (by
      intro z hz
      obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hz
      obtain ⟨e,_,rfl⟩:=List.mem_map.mp hq
      exact (price e).2.2)).trans_eq
    simp [labels,es.len,h,seek]
  change total.result.value=zeroRatio.value+(nums.map labelValue).sum at sum
  rw [weights] at sum
  have zeroValue : zeroRatio.value=0:=by simp [zeroRatio,Fraction.value]
  rw [zeroValue,zero_add] at sum
  refine ⟨sum,
    sum_den_positive nums _ 0 (by decide) pos,digits,?_⟩
  change (labels.map WithGates.gates).sum+total.gates≤_
  have wcost : total.gates≤h*((15*w+5)*width):=by
    change total.gates≤0+nums.length*((15*w+5)*(zeroRatio.width+nums.length*(w+1))) at work
    rwa [Nat.zero_add,len] at work
  exact (Nat.add_le_add tally wcost).trans_eq (Nat.mul_add ..).symm

end MatchingPTAS.WeightBlocks
