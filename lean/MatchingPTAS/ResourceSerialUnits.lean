import MatchingPTAS.CausalAllWeightsSpace
import MatchingPTAS.ResourceSerialValue
/-! # The unit-weight callback of the actual configured known copy
A record supplies its canonical numerator as a stored input field. For all
positive weights, inputUnits is exactly the unsigned magnitude of that field. -/
namespace MatchingPTAS.Resources.Serial
open CausalCall WeightBlocks

theorem input_units_wire {n : ℕ} (r : Record n) : inputUnits r=r.weight.num.natAbs := by
  unfold inputUnits;have pos:=(Rat.num_pos.mpr r.positive).le
  omega

theorem known_units_bound {n k cap} (G : GraphInput n) (W : ℕ) (ints : IntegerInput G W)
    (bank : Bank n k cap) (seen : ∀r∈retained bank,r∈G.records) :
    ∀e,retainedWeight bank inputUnits e≤W := by
  obtain ⟨w,weight,_,rows⟩:=integer_table G W ints
  intro e
  unfold retainedWeight
  split
  · rename_i x h
    have hx:=List.mem_of_find?_eq_some h
    have source:=seen _ hx
    rw [rows x source]
    exact (weight x.edge ((G.mem_records x).mp source).1).2
  · omega

end MatchingPTAS.Resources.Serial
