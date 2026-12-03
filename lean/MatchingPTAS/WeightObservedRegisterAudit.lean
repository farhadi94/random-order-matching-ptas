import MatchingPTAS.WeightPackedDecoderPeak
import MatchingPTAS.WeightOuterRegisterAudit

/-! Output-register accounting at every observed terminal state, from the
same records and directory used by the physical packed finalization. -/
namespace MatchingPTAS.WeightBlocks.StreamingProgram
open Resources Resources.Serial UnknownLength WeightSparseBank Finset
variable {n:ℕ}

def ReportLayout (p:StreamingProgram n) (H:ℕ) (s:WordState p.b p.child) : Prop :=
  let a:=storedArrays p.decoder s.1.erase s.1.keys
  let table:=(readReports p.source p.finalReader p.ids s.1).result
  let raw:=fusedPreparation p.ids table
  let winner:=packedOriginalScore p.ids (storedDigits H) s.2 raw.result
  (∃rs:ReportArrays.rawLists n (indexBits (p.b^p.b)) (routedLimit p.b n),
    rs.val.map (fun row=>row.val.map Subtype.val)=table.map Prod.snd) ∧
  (∃ms:matchedRows n p.b,ms.val.map Subtype.val=raw.result) ∧
  raw.gates=a.preparationCost p.ids ∧ winner.run.result=(a.trueResult p.ids s.2).result ∧
  winner.run.gates≤(a.trueResult p.ids s.2).gates+s.2.length*(H*(2*(H+2)+3)) ∧
  winner.peak≤32*(1+n*(H+2))+6*p.v+64

theorem observed_packed_registers (p:StreamingProgram n)
    (hn:0<n) (G:GraphInput n) (xs:List (InputFraction n))
    (order:xs.map InputFraction.record∈G.uniformOrder.support) :
    let bank:=seenPrefix p.base p.resident p.scan p.ids p.storage p.childReader xs
    ∀z∈bank.2.support,
    (∀i:z.value.1.keys.toFinset,let state:=z.value.1.states i
      ∀visit:DecoderVisit (p.source.rows state) (p.source.radius state),
      visit.bits p.ids (p.b^p.b)≤(packedFinish p.source p.finalReader p.ids bank.1 z.value).peak) ∧
    ReportLayout p bank.1 z.value:=by
  obtain ⟨T,P,route⟩:=p.routed
  intro bank z reached
  obtain ⟨_,packet,table,fields,glob⟩:=seen_register_inputs p hn G xs order T P route z reached
  refine ⟨observed_decoder_peak p hn G xs order T P route z reached,?_⟩
  exact outer_register_audit (storedArrays p.decoder z.value.1.erase z.value.1.keys) _ table
    p.base hn p.ids bank.1 bank.1 G glob p.child p.childMatching packet z.value.2 fields

end MatchingPTAS.WeightBlocks.StreamingProgram
#print axioms MatchingPTAS.WeightBlocks.StreamingProgram.observed_packed_registers
