import MatchingPTAS.WeightExecutedProgram
import MatchingPTAS.WeightOriginalPriceErasure
import MatchingPTAS.WeightRouterFairReaders

/-! An implementation packages one configuration of the physical router.
It is chosen before the graph, order, and precision of the input words. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength

structure StreamingProgram (n : ℕ) where
  b : ℕ
  base : 1<b
  child : Labeled n
  decoder : ChildArrayDecoder child
  resident : ResidentPlan decoder
  scan : ResidentScan resident
  source : ReturnSource decoder (b^b)
  finalReader : JobReader source
  finalWorkspace : JobTrace finalReader
  v : ℕ
  ids : n≤2^v
  storage : ℕ
  childReader : ChildReader child
  routed : ∃ time peak, RoutedChild (b := b) child childReader.resident
    childReader.start childReader.step storage time peak
  childMatching : AlwaysMatching child

namespace StreamingProgram
variable {n : ℕ} (p : StreamingProgram n)

def machine := originalRouter p.base p.resident

def execute (B : ℕ) (xs : List (InputFraction n)) :=
  runOriginalProgram p.base p.resident p.scan p.source p.finalReader p.ids B p.storage p.childReader xs

theorem price_erasure (B : ℕ) (xs : List (InputFraction n)) :
    (p.execute B xs).map MeteredChild.value=(p.execute 0 xs).map MeteredChild.value :=
  finish_price_erasure p.base p.resident p.scan p.source p.finalReader p.ids _ _ _ _ _

end StreamingProgram
end MatchingPTAS.WeightBlocks
