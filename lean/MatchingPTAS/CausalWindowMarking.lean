import MatchingPTAS.CausalStageMask
import MatchingPTAS.CausalFullRisk

/-! Every actual window may begin with independent Bernoulli bits on a
fixed label universe, followed by a uniform order of its selected rows.
The complete past, guard and continuation remain observable. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Concentration PrefixOrders
open scoped Classical NNReal
variable {m : ℕ} {A J S Γ : Type} [DecidableEq A]

def bitWindows (ids : A→Fin m) (visit : J→S→List A→S) (finish : S→List A→ℝ) :
    List (J×Request)→S→Finset A→ℝ
  | [],s,rows=>orderMean rows (finish s)
  | (j,req)::ss,s,rows=>
    let law:=Resources.coin (requestFraction req)
    productMean (fun _ : Fin m=>law) (fun z=>
      let visible:=markedSubset ids rows z
      orderMean visible (fun xs=>bitWindows ids visit finish ss (visit j s xs) (rows \ visible)))

private theorem bit_rate (r : Request) (b : Bool) :
    ((Resources.coin (requestFraction r)) b).toReal=
      if b then (requestFraction r:ℝ) else 1-(requestFraction r:ℝ) := by
  let q:=requestFraction r
  have unit:=requestFraction_unit r
  let p : ℝ≥0:=⟨(q:ℝ),by exact_mod_cast unit.1⟩
  have hp : p≤1:=by change (q:ℝ)≤1;exact_mod_cast unit.2
  rw [calibrated_coin q unit.1 unit.2 p hp rfl]
  cases b with
  | true=>rfl
  | false=>change ((1-p:ℝ≥0):ℝ)=1-(q:ℝ);rw [NNReal.coe_sub hp];rfl

def visitWindows (visit : J→S→List A→S) (s : List J×S) (xs : List A) :=
  match s.1 with | []=>([],s.2) | j::rest=>(rest,visit j s.2 xs)

theorem windows_use_bits (ids : A→Fin m) (visit : J→S→List A→S) (finish : S→List A→ℝ)
    (ss : List (J×Request)) (s : S) (rows : Finset A) (inj : Set.InjOn ids rows) :
    markedRun (visitWindows visit) (fun tail xs=>finish tail.2 xs)
      (ss.map (fun z _=>(requestFraction z.2:ℝ))) (ss.map Prod.fst,s) rows=
      bitWindows ids visit finish ss s rows := by
  induction ss generalizing s rows with
  | nil=>rfl
  | cons step ss ih=>
    obtain ⟨j,req⟩:=step
    simp only [List.map_cons,markedRun,visitWindows,bitWindows]
    let F (U : Finset A):=orderMean U (fun xs=>bitWindows ids visit finish ss (visit j s xs) (rows \ U))
    have swap:=subset_pay (Resources.coin (requestFraction req)) (requestFraction req:ℝ)
      (bit_rate req true) (bit_rate req false) ids rows inj F
    change _=productMean _ (fun z=>F (markedSubset ids rows z))
    rw [swap]
    apply sum_congr rfl;intro U _
    congr 1
    unfold F
    congr 1;funext xs
    exact ih (visit j s xs) (rows \ U) (inj.mono (sdiff_subset : rows \ U⊆rows))

theorem physical_bit_windows {n k cap b : ℕ} (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (ss : List (Window k×Request)) (G : GraphInput n)
    (id : Edge n ↪ Fin m) (spec : Extraction k b) (r : ℝ) (E : Set (SampledRun n k cap b G)) :
    let D:=stageMax ss
    let A:=(fullSample c spec G r) ⁻¹' E
    ((traceSampleLaw c colors guard ss G spec r).toOuterMeasure E).toReal=
      oneMean (independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)) (fun t=>
        bitWindows (fun x=>id x.edge) (staticCell c guard D id t)
          (fun state tail=>((staticTail c guard D id t state tail).toOuterMeasure A).toReal)
          ss (tracedStart colors guard) G.records) := by
  intro D A
  rw [full_trace_risk c colors guard ss G id spec r E]
  congr 1;funext t
  exact windows_use_bits (fun (x : Record n)=>id x.edge) (staticCell c guard D id t)
    (fun state tail=>((staticTail c guard D id t state tail).toOuterMeasure A).toReal) ss (tracedStart colors guard) G.records
    (fun x hx y hy eq=>UnknownLength.record_injective G hx hy (id.injective eq))

end MatchingPTAS.CausalCall
