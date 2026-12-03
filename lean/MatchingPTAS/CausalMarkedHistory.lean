import MatchingPTAS.CausalOriginalHistory
import MatchingPTAS.CausalOuterLottery

/-! Equality with independent original-label marks for every joint trace
event, before projecting to an output matching. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset PrefixOrders Resources Concentration
variable {n k cap b : ℕ}

theorem traced_append (c : CopyCode n k cap b) (guard : Frame n k cap b → Bool)
    (q : PMF (FullHistory n k cap b)) (a b : List (Op (Window k) (Record n))) :
    tracedOps c guard q (a++b)=tracedOps c guard (tracedOps c guard q a) b := by
  induction a generalizing q with
  | nil=>rfl
  | cons op rest ih=>exact ih _

def tracedBlock (c : CopyCode n k cap b) (guard : Frame n k cap b → Bool)
    (s : List (Window k) × PMF (FullHistory n k cap b)) (xs : List (Record n)) :
    List (Window k) × PMF (FullHistory n k cap b) :=
  match s.1 with
  | []=>([],s.2)
  | j::rest=>(rest,tracedOps c guard (s.2.bind (tracedOp c guard (.boundary j))) (xs.map (.arrival (some j))))

def tracedEnd (c : CopyCode n k cap b) (guard : Frame n k cap b → Bool)
    (A : Set (FullHistory n k cap b)) (s : List (Window k) × PMF (FullHistory n k cap b)) (xs : List (Record n)) :=
  ((tracedOps c guard s.2 (xs.map (.arrival none))).toOuterMeasure A).toReal

private theorem zero_window (r s : ℕ) (f : ℕ → ℝ) : binomialMean 0 r s f=f s := by
  induction r generalizing s with
  | zero=>rfl
  | succ r ih=>simp [binomialMean,ih]

private theorem blocks_event (c : CopyCode n k cap b) (guard : Frame n k cap b → Bool)
    (ss : List (Window k × Request)) (q : PMF (FullHistory n k cap b)) (xs : List (Record n)) (A : Set (FullHistory n k cap b)) :
    (((drawPlan xs.length ss).bind (fun p=>tracedOps c guard q (blockTrace p xs))).toOuterMeasure A).toReal=
      windowRun (tracedBlock c guard) (tracedEnd c guard A)
        (ss.map (fun z _=>(requestFraction z.2:ℝ))) (ss.map Prod.fst,q) xs := by
  induction ss generalizing q xs with
  | nil=>simp [drawPlan,blockTrace,windowRun,tracedEnd]
  | cons z ss ih=>
    obtain ⟨j,_|p⟩:=z
    · simp only [drawPlan,PMF.bind_map,Function.comp_def,blockTrace,List.take_zero,List.drop_zero,List.map_nil,
        List.map_cons,windowRun,requestFraction,Rat.cast_zero,zero_window]
      exact ih _ _
    · simp only [drawPlan,PMF.bind_bind,PMF.bind_map,Function.comp_def,blockTrace,tracedOps,traced_append,
        List.map_cons,windowRun,requestFraction]
      rw [finite_bind_event]
      unfold oneMean
      rw [←quota_draw_mean (clippedChance p) (requestFraction_unit (.random p)).1 (requestFraction_unit (.random p)).2]
      apply sum_congr rfl;intro m _
      have same : quotaDraw (clippedChance p) xs.length=quotaDraw p xs.length := by
        have h : 0≤clippedChance p ∧ clippedChance p≤1:=requestFraction_unit (.random p)
        have idem : clippedChance (clippedChance p)=clippedChance p := by
          change min 1 (max 0 (clippedChance p))=clippedChance p
          rw [max_eq_right h.1,min_eq_right h.2]
        simp only [quotaDraw,idem]
      rw [same]
      congr 1
      have ind:=ih ((tracedBlock c guard (j::ss.map Prod.fst,q) (xs.take m.val)).2) (xs.drop m.val)
      simpa only [List.length_drop,tracedBlock,requestFraction] using ind

/-- The event may inspect all pregenerated colors, all labeled replay
outcomes, every physical vote, each record and its window, all intermediate
states, and all guard outcomes simultaneously. -/
theorem marked_history_event (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (ss : List (Window k × Request)) (G : GraphInput n)
    (A : Set (FullHistory n k cap b)) :
    (((originalHistoryLaw c colors guard ss G).map OriginalHistory.history).toOuterMeasure A).toReal=
      markedRun (tracedBlock c guard) (tracedEnd c guard A)
        (ss.map (fun z _=>(requestFraction z.2:ℝ))) (ss.map Prod.fst,tracedStart colors guard) G.records := by
  rw [←window_run_law]
  let kernel:=fun xs : List (Record n)=>(drawPlan G.records.card ss).bind
    (fun plan=>tracedOps c guard (tracedStart colors guard) (blockTrace plan xs))
  have obs : (originalHistoryLaw c colors guard ss G).map OriginalHistory.history=G.uniformOrder.bind kernel := by
    unfold originalHistoryLaw
    simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,kernel]
    congr 1;funext xs;congr 1;funext plan;apply PMF.map_id
  rw [obs,PMF.toOuterMeasure_bind_apply,
    tsum_eq_sum (s:=G.orders) (fun xs hx=>show G.uniformOrder xs * (kernel xs).toOuterMeasure A=0 by
      rw [(G.uniformOrder.apply_eq_zero_iff xs).mpr (fun h=>hx ((G.mem_orders _).mpr ((G.uniformOrder_support _).mp h))),zero_mul])]
  rw [ENNReal.toReal_sum (fun xs _=>ENNReal.mul_ne_top (G.uniformOrder.apply_ne_top xs) (by
    rw [PMF.toOuterMeasure_apply];exact (kernel xs).tsum_coe_indicator_ne_top A))]
  simp only [ENNReal.toReal_mul]
  rw [←UnknownLength.input_order_mean]
  apply sum_congr rfl;intro xs hx
  congr 1
  have count:=((G.mem_orders xs).mp hx).length_eq
  have eq : G.records.card=xs.length:=by simpa using count.symm
  dsimp only [kernel];rw [eq]
  exact blocks_event c guard ss _ xs A

end MatchingPTAS.CausalCall
