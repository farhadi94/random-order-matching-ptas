import MatchingPTAS.CausalWindowMarking
import MatchingPTAS.CausalReplayWindow

/-! One probability kernel for the actual original input, factored at any
window boundary. Future experiments may retain all chronological states
and all previously exposed immutable hash columns. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources PrefixOrders Concentration
open scoped Classical ENNReal
variable {A J S T : Type} [DecidableEq A] {m : ℕ}

def orderKernel (rows : Finset A) : PMF (List A) :=
  PMF.uniformOfFinset (orders rows) ⟨rows.toList,mem_orders.mpr (List.Perm.refl _)⟩

theorem order_event (rows : Finset A) (next : List A→PMF T) (E : Set T) :
    (((orderKernel rows).bind next).toOuterMeasure E).toReal=orderMean rows (fun xs=>((next xs).toOuterMeasure E).toReal) := by
  rw [PMF.toOuterMeasure_bind_apply,tsum_eq_sum (s:=orders rows) (fun xs h=>by
    rw [show orderKernel rows xs=0 from PMF.uniformOfFinset_apply_of_notMem _ h,zero_mul])]
  rw [ENNReal.toReal_sum (fun xs _=>ENNReal.mul_ne_top ((orderKernel rows).apply_ne_top xs)
    (by rw [PMF.toOuterMeasure_apply];exact (next xs).tsum_coe_indicator_ne_top E))]
  unfold orderMean
  rw [sum_div]
  apply sum_congr rfl;intro xs hx
  rw [show orderKernel rows xs=((orders rows).card:ℝ≥0∞)⁻¹ from PMF.uniformOfFinset_apply_of_mem _ hx]
  simp [div_eq_mul_inv,mul_comm,card_orders]

def windowKernel (ids : A→Fin m) (visit : J→S→List A→S) (finish : S→List A→PMF T) :
    List (J×Request)→S→Finset A→PMF T
  | [],s,rows=>(orderKernel rows).bind (finish s)
  | (j,req)::ss,s,rows=>
    (independentFields (fun _ : Fin m=>Resources.coin (requestFraction req))).bind fun z=>
      let visible:=markedSubset ids rows z
      (orderKernel visible).bind fun xs=>windowKernel ids visit finish ss (visit j s xs) (rows \ visible)

theorem kernel_observable (ids : A→Fin m) (visit : J→S→List A→S) (finish : S→List A→PMF T)
    (ss : List (J×Request)) (s : S) (rows : Finset A) (E : Set T) :
    ((windowKernel ids visit finish ss s rows).toOuterMeasure E).toReal=
      bitWindows ids visit (fun s xs=>((finish s xs).toOuterMeasure E).toReal) ss s rows := by
  induction ss generalizing s rows with
  | nil=>exact order_event ..
  | cons step ss ih=>
    obtain ⟨j,req⟩:=step
    simp only [windowKernel,bitWindows,finite_bind_event,field_mean,order_event,ih]

theorem physical_window_kernel {n k cap b : ℕ} (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (ss : List (Window k×Request)) (G : GraphInput n)
    (id : Edge n ↪ Fin m) (spec : Extraction k b) (r : ℝ) :
    let D:=stageMax ss
    traceSampleLaw c colors guard ss G spec r=
      (independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)).bind (fun t=>
        (windowKernel (fun (x : Record n)=>id x.edge) (staticCell c guard D id t) (staticTail c guard D id t)
          ss (tracedStart colors guard) G.records).map (fullSample c spec G r)) := by
  intro D
  apply PMF.ext;intro x
  apply (ENNReal.toReal_eq_toReal_iff' ((traceSampleLaw ..).apply_ne_top x) ((PMF.bind _ _).apply_ne_top x)).mp
  rw [←PMF.toOuterMeasure_apply_singleton,←PMF.toOuterMeasure_apply_singleton,
    physical_bit_windows c colors guard ss G id spec r {x},finite_bind_event]
  congr 1;funext t
  rw [PMF.toOuterMeasure_map_apply,kernel_observable]

/-- Previously acquired coins and observed order can be sampled first,
then any future cells processed separately. -/
def boundaryKernel (ids : A→Fin m) (visit : J→S→List A→S) :
    List (J×Request)→S→Finset A→PMF (S×Finset A)
  | [],s,S=>PMF.pure (s,S)
  | (j,req)::ss,s,S=>
    (independentFields (fun _ : Fin m=>Resources.coin (requestFraction req))).bind fun z=>
      let visible:=markedSubset ids S z
      (orderKernel visible).bind fun xs=>boundaryKernel ids visit ss (visit j s xs) (S \ visible)

theorem split_kernel (ids : A→Fin m) (visit : J→S→List A→S) (finish : S→List A→PMF T)
    (past future : List (J×Request)) (s : S) (rows : Finset A) :
    windowKernel ids visit finish (past++future) s rows=(boundaryKernel ids visit past s rows).bind
      (fun pair=>windowKernel ids visit finish future pair.1 pair.2) := by
  induction past generalizing s rows with
  | nil=>simp [boundaryKernel,PMF.pure_bind]
  | cons step past ih=>rcases step with ⟨j,req⟩;simp only [List.cons_append,windowKernel,boundaryKernel,PMF.bind_bind,ih]

end MatchingPTAS.CausalCall
