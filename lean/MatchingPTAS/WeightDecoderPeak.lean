import MatchingPTAS.WeightRouterEOFListRegisters

/-! The reached router charges the scratch used by each child visit in
the same call to the final routine that reads the child's output. -/
namespace MatchingPTAS.WeightBlocks
open CausalCall Resources Resources.Serial Resources.Serial.ProbeWires UnknownLength WeightSparseBank Finset Improvement
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

/-- Registers at one point in the decoder. Partial filter outputs and local
candidates range over the entire capacity of their respective source arrays. -/
structure DecoderVisit (raw:List (Record n)) (L:ℕ) where
  regionIndex:Fin ((n+1)^L)
  incumbent:Finset (Edge n)
  retained:incumbent⊆edgeSet raw.toFinset
  selected:List (Record n)
  uniqueRows:List (Record n)
  partialRows:List (Edge n)
  earlier:List (Edge n)
  proposed:List (Edge n)
  update:Edge n
  loopIndex:ℕ
  subsetIndex:ℕ
  selectedSize:selected.length≤raw.length
  uniqueSize:uniqueRows.length≤raw.length
  partialSize:partialRows.length≤raw.length
  earlierSize:earlier.length≤L^2
  proposedSize:proposed.length≤L^2

def DecoderVisit.bits {raw:List (Record n)} {L:ℕ} (visit:DecoderVisit raw L) (ids:n≤2^v) (W:ℕ) :=
  let u:=indexBits (L^2*W)
  let B:=indexBits W
  let E:=edgeSet raw.toFinset
  let s:=region n L visit.regionIndex
  let vs:=vertexRows s
  let word:=edgeWords ids (edgeArray E)++edgeWords ids (edgeArray visit.incumbent)++edgeWords ids visit.partialRows++
    edgeWords ids visit.earlier++edgeWords ids visit.proposed
  let rows:=raw.flatMap (recordLayout v B)++visit.selected.flatMap (recordLayout v B)++visit.uniqueRows.flatMap (recordLayout v B)
  let cursors:=highBits (fromNat ((v+1)*L+1) visit.loopIndex)++highBits (fromNat (L^2+1) visit.subsetIndex)
  let active:=max (listProbeWires ids (bufferBank raw) inputUnits u E visit.incumbent s).length
    (installSearchWires ids (bufferBank raw) inputUnits u E s).length
  let data:=vertexWords ids (List.finRange n)++vertexWords ids vs.rows++word
  rows.length+cursors.length+data.length+(decodedVertexWires ids L visit.regionIndex).length+active+
    (updateEdgeWires ids vs (edgeArray visit.incumbent) visit.earlier visit.update).length

theorem reached_decoder_peak (f:ReturnSource D (b^b)) (reader:JobReader f) (hb:1<b) (ids:n≤2^v)
    (G:GraphInput n) (xs:List (Record n)) (source:∀x∈xs,x∈G.records) (s:OrderedDirectory b A.core.State)
    (live:s.erase∈(run (rules n b) A.core.start (step A) xs).support) (i:s.keys.toFinset)
    (visit:DecoderVisit (f.rows (s.states i)) (f.radius (s.states i))) (width:ℕ) (rows:List (Record n)) :
    visit.bits ids (b^b)≤(physicalFinish f reader ids width (s,rows)).peak:=by
  let raw:=f.rows (s.states i)
  let L:=f.radius (s.states i)
  have inputs:=reached_array_inputs f hb ids G xs source s live i
  have measured:visit.bits ids (b^b)≤listScratchBits n v (b^b) L raw.length:=
    array_boundary_registers ids (bufferBank raw) inputUnits (b^b) L visit.regionIndex (edgeSet raw.toFinset)
      visit.incumbent visit.retained inputs.1 inputs.2.1 raw visit.selected visit.uniqueRows le_rfl
      visit.selectedSize visit.uniqueSize visit.partialRows visit.earlier visit.proposed visit.partialSize
      visit.earlierSize visit.proposedSize visit.update visit.loopIndex visit.subsetIndex
  apply (measured.trans inputs.2.2.2).trans
  change listScratchBits n v (b^b) f.radiusLimit f.rowsLimit≤finishBits b width n v f.radiusLimit f.rowsLimit rows.length reader.scratch
  dsimp only [finishBits]
  omega

end MatchingPTAS.WeightBlocks
#print axioms MatchingPTAS.WeightBlocks.reached_decoder_peak
