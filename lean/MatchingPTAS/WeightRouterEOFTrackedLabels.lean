import MatchingPTAS.WeightRouterEOFTracked
import MatchingPTAS.WeightRouterEOFCanonical
import MatchingPTAS.WeightRouterEOFJoint

namespace MatchingPTAS.WeightBlocks
open CausalCall Resources Resources.Serial Resources.Serial.ProbeWires UnknownLength Finset
variable {n v:ℕ}

def finalSearchWork (n W v L m:ℕ) :=
  let u:=indexBits (L^2*W)
  m^2*(18*v+6*indexBits W+9)+W*n*iterationWork n m v u L+(m+m^2*(6*v+6*indexBits W+6))

def trackedRows (ids:n≤2^v) (W L:ℕ) (xs:List (Record n)) :=
  let first:=canonicalRows ids (indexBits W) xs
  let words:=indexBits (L^2*W)
  let sol:=trackedLoop ids (bufferBank xs) inputUnits words L (xs.map Record.edge) (W*n) ∅ 0
  let labels:=maskedLabels ids (indexBits W) xs ((xs.map Record.edge).map (fun e=>decide (e∈sol.result)))
  (⟨labels.result,first.gates+sol.gates+labels.gates⟩:WithGates (List (Record n)))

theorem tracked_rows (ids:n≤2^v) (G:GraphInput n) (W L:ℕ) (integer:IntegerInput G W)
    (xs:List (Record n)) (orig:∀x∈xs,x∈G.records) :
    let y:=trackedRows ids W L xs
    y.result=(maskOutput ids W L xs).result ∧ y.gates≤finalSearchWork n W v L xs.length := by
  intro y
  let u:=indexBits (L^2*W)
  let E:=edgeSet xs.toFinset
  have origEdges:(xs.map Record.edge).toFinset=E:=by ext e;simp [E,edgeSet]
  have fit:L^2*W<2^u:=Nat.lt_pow_succ_log_self (b:=2) (by decide) _
  have all (x)(h:x∈xs):recordBound (indexBits W) x:=integer_record_fields W G integer x (orig x h)
  have weights:∀e,retainedWeight (bufferBank xs) inputUnits e≤W:=known_units_bound G W integer _ (fun x h=>orig x (buffer_rows xs ▸ h))
  have loop:=tracked_loop ids (bufferBank xs) inputUnits u W L (xs.map Record.edge) (by simp) (W*n) ∅ (empty_subset _)
    0 weights fit
  have same:=loop.1
  rw [origEdges] at same
  let sol:=trackedLoop ids (bufferBank xs) inputUnits u L (xs.map Record.edge) (W*n) ∅ 0
  let M:=sol.result
  let bs:=(xs.map Record.edge).map (fun e=>decide (e∈M))
  have keep:readMask xs bs=xs.filter (fun r=>decide (r.edge∈M)):=by
    simp only [bs,List.map_map,Function.comp_def];simpa using read_mask xs (fun r=>decide (r.edge∈M)) []
  have ok (x)(h:x∈readMask xs bs):recordBound (indexBits W) x:=all x (List.mem_filter.mp (keep ▸ h)).1
  have d:=(distinct_rows ids (indexBits W) (readMask xs bs) ok).2
  have len:(readMask xs bs).length≤xs.length:=keep ▸ List.length_filter_le _ _
  have price:(maskedLabels ids (indexBits W) xs bs).gates≤xs.length+xs.length^2*(6*v+6*indexBits W+6):=
    Nat.add_le_add_left (d.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left len 2))) _
  have original:=(canonical_rows ids (indexBits W) G xs orig all).2
  refine ⟨?_,Nat.add_le_add (Nat.add_le_add original (by simpa using loop.2)) price⟩
  change (maskedLabels ids (indexBits W) xs ((xs.map Record.edge).map (fun e=>decide (e∈sol.result)))).result=_
  dsimp only [sol];rw [same];rfl

end MatchingPTAS.WeightBlocks
