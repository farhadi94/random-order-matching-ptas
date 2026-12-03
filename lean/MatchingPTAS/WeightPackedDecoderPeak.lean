import MatchingPTAS.WeightSeenRegisterInputs
import MatchingPTAS.WeightPackedFinish

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength WeightSparseBank
variable {n b v:ℕ} {A:Labeled n} {D:ChildArrayDecoder A}

/-- The same local register use is charged by the executed, packed
original-weight finalizer, for the width stored in its incoming state. -/
theorem packed_decoder_peak (f:ReturnSource D (b^b)) (reader:JobReader f) (hb:1<b) (ids:n≤2^v)
    (G:GraphInput n) (xs:List (Record n)) (source:∀x∈xs,x∈G.records) (s:OrderedDirectory b A.core.State)
    (live:s.erase∈(run (rules n b) A.core.start (step A) xs).support) (i:s.keys.toFinset)
    (visit:DecoderVisit (f.rows (s.states i)) (f.radius (s.states i))) (H:ℕ) (rows:List (Record n)) :
    visit.bits ids (b^b)≤(packedFinish f reader ids H (s,rows)).peak:=
  (reached_decoder_peak f reader hb ids G xs source s live i visit H rows).trans
    (packed_keeps_workspace f reader ids H (s,rows))

namespace StreamingProgram

theorem observed_decoder_peak (p:StreamingProgram n) (hn:0<n) (G:GraphInput n) (xs:List (InputFraction n))
    (order:xs.map InputFraction.record∈G.uniformOrder.support) (T P:ℕ)
    (fund:RoutedChild (b:=p.b) p.child p.childReader.resident p.childReader.start p.childReader.step p.storage T P) :
    let bank:=seenPrefix p.base p.resident p.scan p.ids p.storage p.childReader xs
    ∀z∈bank.2.support,let dir:=z.value.1
    ∀i:dir.keys.toFinset,∀visit:DecoderVisit (p.source.rows (dir.states i)) (p.source.radius (dir.states i)),
      visit.bits p.ids (p.b^p.b)≤(packedFinish p.source p.finalReader p.ids bank.1 z.value).peak:=by
  intro bank z hz dir i visit
  have perm:=(G.uniformOrder_support _).mp order
  have src (x)(hx:x∈xs.map InputFraction.record):x∈G.records:=Finset.mem_toList.mp (perm.mem_iff.mp hx)
  have live:=(seen_register_inputs p hn G xs order T P fund z hz).1
  exact packed_decoder_peak p.source p.finalReader p.base p.ids G _ src dir live i visit bank.1 z.value.2

end StreamingProgram
end MatchingPTAS.WeightBlocks
#print axioms MatchingPTAS.WeightBlocks.StreamingProgram.observed_decoder_peak
