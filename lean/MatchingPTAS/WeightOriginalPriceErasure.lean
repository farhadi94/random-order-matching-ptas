import MatchingPTAS.WeightOriginalOrderExecution
import MatchingPTAS.WeightRouterPhysicalFinish

/-! Pricing the same instructions at different precision bounds changes
only the counters. Even setting the pricing parameter to zero preserves
the complete output law on every list of binary input records. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength WeightSparseBank
set_option allowUnsafeReducibility true in
attribute [local reducible] orderedMachine keepOriginal

variable {n b v : ℕ} {A : Labeled n} {D : ChildArrayDecoder A}

theorem dispatch_price_erasure (hb : 1<b) (r : ResidentPlan D) (sc : ResidentScan r) (ids : n≤2^v)
    (B B' S : ℕ) (c : ChildReader A) (state) (x : Record n) :
    (scanDispatch hb r sc ids B S c.resident c.start c.step state x).map MeteredChild.value=
    (scanDispatch hb r sc ids B' S c.resident c.start c.step state x).map MeteredChild.value := by
  simp only [scanDispatch,billedDispatch,PMF.map_comp]
  rfl

theorem word_price_erasure (hb : 1<b) (r : ResidentPlan D) (sc : ResidentScan r) (ids : n≤2^v)
    (B B' S : ℕ) (c : ChildReader A) (xs : List (InputFraction n)) :
    (readOriginalWords hb r sc ids B S c xs).map MeteredChild.value=
    (readOriginalWords hb r sc ids B' S c xs).map MeteredChild.value := by
  induction xs using List.reverseRecOn with
  | nil =>
    change (startOriginal (A:=A) (b:=b) B).map MeteredChild.value=(startOriginal B').map MeteredChild.value
    simp only [startOriginal,PMF.pure_map]
  | append_singleton ys a ih =>
    let add:=fun z : MeteredChild (OrderedDirectory b A.core.State × List (Record n))=>
      (⟨z.value,z.stored,a.convert.gates+4*a.width+2*v+z.work,max (13*a.width+5+2*v) (2*a.width+2*v+z.peak)⟩ : MeteredChild _)
    let after:=fun price s=>(scanDispatch hb r sc ids price S c.resident c.start c.step s a.decoded).map add
    have extend (price : ℕ) : readOriginalWords hb r sc ids price S c (ys++[a])=
        childThen (readOriginalWords hb r sc ids price S c ys) (after price):=by
      simp [readOriginalWords,inputRead,List.foldl_append,after,add]
    rw [extend,extend,child_then_law,child_then_law]
    change ((readOriginalWords hb r sc ids B S c ys).map MeteredChild.value).bind _=
      ((readOriginalWords hb r sc ids B' S c ys).map MeteredChild.value).bind _
    rw [ih]
    apply congrArg (PMF.bind _)
    funext s
    simp only [after,PMF.map_comp]
    exact dispatch_price_erasure hb r sc ids B B' S c s a.decoded

theorem finish_price_erasure (hb : 1<b) (r : ResidentPlan D) (sc : ResidentScan r) (f : ReturnSource D (b^b))
    (reader : JobReader f) (ids : n≤2^v) (B B' S : ℕ) (c : ChildReader A) (xs : List (InputFraction n)) :
    let complete:=fun price=>finishOriginalWords hb r sc ids price S c (physicalFinish f reader ids price) xs
    (complete B).map MeteredChild.value=(complete B').map MeteredChild.value := by
  intro complete
  change ((readOriginalWords hb r sc ids B S c xs).map _).map MeteredChild.value=
    ((readOriginalWords hb r sc ids B' S c xs).map _).map MeteredChild.value
  rw [PMF.map_comp,PMF.map_comp]
  let output:=fun state=>(physicalFinish f reader ids 0 state).value
  change (readOriginalWords hb r sc ids B S c xs).map (output ∘ MeteredChild.value)=
    (readOriginalWords hb r sc ids B' S c xs).map (output ∘ MeteredChild.value)
  rw [←PMF.map_comp,←PMF.map_comp,word_price_erasure hb r sc ids B B' S c xs]

end MatchingPTAS.WeightBlocks
