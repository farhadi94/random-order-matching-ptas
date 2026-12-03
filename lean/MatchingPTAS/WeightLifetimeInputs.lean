import MatchingPTAS.WeightCopyBitBudget
import MatchingPTAS.ResourceSerialConfiguredBill

/-! Every record charged to a length guess belongs to its bounded-integer
subgraph. This includes keys retired before EOF and partially filled
horizons. The precision bound does not use the original weight range. -/
namespace MatchingPTAS.CausalCall
open Resources Resources.Serial WeightBlocks WeightSparseBank Finset

theorem elapsed_input {n b : ℕ} (hb : 1<b) (G : GraphInput n) (xs : List (Record n))
    (source : ∀x∈xs,x∈G.records) (v : Fin xs.length × Key b) (N : ℕ) :
    let S := input G b v.2.1 v.2.2
    IntegerInput S (b^b) ∧
      ∀x∈elapsedRows xs v N, GoodLabel S (b^b) x := by
  intro S
  have integers : IntegerInput S (b^b) := by
    intro e he
    obtain ⟨lo,hi,_⟩:=integer_bounds G hb v.2.1 v.2.2 e he
    exact ⟨_,rfl,(by omega : 1≤b).trans lo,hi.le⟩
  refine ⟨integers,?_⟩
  intro x hx
  unfold elapsedRows at hx
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ((List.take_sublist _ _).subset hx)
  have pass:=of_decide_eq_true (List.mem_filter.mp hi).2
  let y:=xs[i.val]
  have present : y∈G.records:=source _ (List.getElem_mem ..)
  have hit : v.2∈WeightBlocks.hits b y:=pass.2.1
  have actual : reweight b v.2.1 v.2.2 y ∈ S.records := by
    rw [show S.records=_ from input_records G b v.2.1 v.2.2]
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨present,(mem_hits ..).mp hit⟩,rfl⟩
  refine ⟨actual,?_⟩
  obtain ⟨he,hw⟩:=(S.mem_records _).mp actual
  obtain ⟨z,weight,_,ub⟩:=integers _ he
  change Fits (b^b) _ ∧ Fits (b^b) _
  rw [hw,weight]
  have room:=ub.trans_lt (b^b).lt_two_pow_self
  have positive : 1<2^(b^b):=Nat.one_lt_two_pow (pow_ne_zero b (by omega : b≠0))
  simpa [Fits] using And.intro room positive

end MatchingPTAS.CausalCall
