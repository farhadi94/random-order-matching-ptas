import MatchingPTAS.WeightObservedFinish
import MatchingPTAS.WeightPackedFinish
import MatchingPTAS.WeightSeenRows

noncomputable section
namespace MatchingPTAS.WeightBlocks.StreamingProgram
open Resources Resources.Serial UnknownLength
variable {n:ℕ} (p:StreamingProgram n)

/-- Read the original fractions once and compare the packed original weights
at the width reached by this input itself. -/
def runInput (xs:List (InputFraction n)) :=
  p.runWithFinish (packedFinish p.source p.finalReader p.ids) xs

theorem packed_receipt (hn:0<n) (xs:List (InputFraction n)) (B:ℕ) (fit:∀x∈xs,x.width≤B) :
    (p.runInput xs).map MeteredChild.value=(p.execute B xs).map MeteredChild.value ∧
    ∀z∈(p.runInput xs).support,∃f∈(p.execute B xs).support,z.value=f.value ∧
      z.work≤f.work+38*(xs.length+1+(B+1)^2)*(f.peak+B+1) ∧ z.peak≤38*(f.peak+B+1) := by
  apply p.observed_finish_receipt 4 _ xs B fit
  intro bank a ha
  exact packed_finish_cost p.source p.finalReader p.ids hn bank.1 a.value
    (seen_rows_fit p.base p.resident p.scan p.ids p.storage p.childReader xs a ha)

end MatchingPTAS.WeightBlocks.StreamingProgram
