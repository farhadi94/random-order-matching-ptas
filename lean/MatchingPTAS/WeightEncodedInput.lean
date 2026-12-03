import MatchingPTAS.ResourceInputFractions

/-! Fix any positive binary fraction representing the weight of each original
edge. Feeding those representations in random order and reducing on arrival
preserves the entire output distribution. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial

def outputFromWords {n : ℕ} (A : OnePass n) (G : GraphInput n) (encode : Record n → InputFraction n) :=
  (G.uniformOrder.map (List.map encode)).bind (fun xs=>(readInput A A.start xs).1.bind A.finish)

theorem output_from_words {n : ℕ} (A : OnePass n) (G : GraphInput n) (encode : Record n → InputFraction n)
    (B : ℕ) (fits : ∀x∈G.records,(encode x).width≤B)
    (decodes : ∀x∈G.records,(encode x).record=x) : outputFromWords A G encode=A.output G := by
  unfold outputFromWords OnePass.output
  rw [PMF.bind_map]
  rw [←PMF.bindOnSupport_eq_bind,←PMF.bindOnSupport_eq_bind G.uniformOrder (fun xs=>(A.read A.start xs).bind A.finish)]
  apply congrArg (PMF.bindOnSupport G.uniformOrder)
  funext xs live
  have perm:=(G.uniformOrder_support xs).mp live
  have origin (x) (h:x∈xs) : x∈G.records:=Finset.mem_toList.mp (perm.mem_iff.mp h)
  have width (r) (h:r∈xs.map encode) : r.width≤B:=by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
    exact fits x (origin x hx)
  obtain ⟨out,_⟩:=read_input A A.start (xs.map encode) B width
  have same : (xs.map encode).map InputFraction.record=xs := by
    rw [List.map_map]
    conv_rhs => rw [←List.map_id xs]
    exact List.map_congr_left (fun x h=>decodes x (origin x h))
  change (readInput A A.start (xs.map encode)).1.bind A.finish=_
  rw [out,same]

end MatchingPTAS.Resources.Serial
