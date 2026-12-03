import MatchingPTAS.ResourceClockTrace
import MatchingPTAS.ResourceWindowRun
import MatchingPTAS.PrefixInput

/-! # Distribution of the actual known-length one-pass output under random order -/
namespace MatchingPTAS.Resources
open PrefixOrders
variable {n : ℕ} {J W : Type}

private theorem eval_rows (pr : QuotaProgram n J W) (q : PMF W) (j : Option J) (xs : List (Record n)) :
    evalOps pr q (xs.map (.arrival j))=xs.foldl (fun z x=>z.bind (fun w=>pr.offer j w x)) q := by
  induction xs generalizing q with
  | nil=>rfl
  | cons x xs ih=>exact ih _

private theorem mean0 (r s : ℕ) (f : ℕ→ℝ) : binomialMean 0 r s f=f s := by
  induction r generalizing s with
  | zero=>rfl
  | succ r ih=>simp [binomialMean,ih]

private theorem atom_mix {A O : Type} [Fintype A] (d : PMF A) (k : A→PMF O) (out:O) :
    ((d.bind k) out).toReal=∑i : A,(d i).toReal*((k i) out).toReal := by
  simp only [PMF.bind_apply,tsum_fintype]
  rw [ENNReal.toReal_sum (fun i _=>ENNReal.mul_ne_top (d.apply_ne_top i) ((k i).apply_ne_top out))]
  simp only [ENNReal.toReal_mul]

private theorem blockLaw (pr : QuotaProgram n J W) (ss : List (J×Request)) (q : PMF W)
    (xs : List (Record n)) (out : Finset (Edge n)) :
    (((drawPlan xs.length ss).bind
      (fun plan=>(evalOps pr q (blockTrace plan xs)).bind pr.finish)) out).toReal =
    windowRun (physicalBlock pr) (fun s ys=>(physicalTail pr s ys out).toReal)
      (ss.map (fun z _=>(requestFraction z.2:ℝ))) (ss.map Prod.fst,q) xs := by
  induction ss generalizing q xs with
  | nil=>simp [drawPlan,blockTrace,eval_rows,windowRun,physicalTail]
  | cons z ss ih=>
    obtain ⟨j,_|p⟩:=z
    · simp only [drawPlan,PMF.bind_map,Function.comp_def,blockTrace,List.take_zero,List.drop_zero,List.map_nil,
        List.map_cons,windowRun,requestFraction,Rat.cast_zero,mean0]
      exact ih _ _
    · simp only [drawPlan,PMF.bind_bind,PMF.bind_map,Function.comp_def,blockTrace,evalOps,eval_append,eval_rows,
        List.map_cons,windowRun,requestFraction]
      rw [atom_mix,←quota_draw_mean (clippedChance p) (requestFraction_unit (.random p)).1
        (requestFraction_unit (.random p)).2]
      apply Finset.sum_congr rfl;intro m _
      have qeq : quotaDraw (clippedChance p) xs.length=quotaDraw p xs.length := by
        have bounds : 0≤clippedChance p ∧ clippedChance p≤1 := requestFraction_unit (.random p)
        have idem : clippedChance (clippedChance p)=clippedChance p := by
          change min 1 (max 0 (clippedChance p))=clippedChance p
          rw [max_eq_right bounds.1,min_eq_right bounds.2]
        simp only [quotaDraw,idem]
      rw [qeq]
      congr 1
      have eq := ih ((physicalBlock pr (j::ss.map Prod.fst,q) (xs.take m.val)).2) (xs.drop m.val)
      simpa only [List.length_drop,physicalBlock,requestFraction] using eq

/-- For every possible output matching, the probability of that output by
the actual physical machine equals the independent mark-and-order description.
No future label is passed to any machine transition. -/
theorem actual_marked_output (pr : QuotaProgram n J W) (ss : List (J×Request))
    (S : Finset (Record n)) (out : Finset (Edge n)) :
    let M:=quotaMachine pr (drawPlan S.card ss)
    orderMean S (fun xs=>(((M.read M.start xs).bind M.finish) out).toReal) =
      markedRun (physicalBlock pr) (fun s ys=>(physicalTail pr s ys out).toReal)
        (ss.map (fun z _=>(requestFraction z.2:ℝ))) (ss.map Prod.fst,pr.start) S := by
  intro M
  rw [←window_run_law]
  unfold orderMean;congr 1
  apply Finset.sum_congr rfl;intro xs hx
  have size : xs.length=S.card := order_length hx
  dsimp only [M];rw [←size]
  exact (congrArg (fun d : PMF (Finset (Edge n))=>(d out).toReal) (quota_clock_output pr ss xs)).trans (blockLaw pr ss pr.start xs out)

/-- The same identity in the input model's OnePass.output notation. -/
theorem original_output_atom (pr : QuotaProgram n J W) (ss : List (J×Request))
    (G : GraphInput n) (out : Finset (Edge n)) :
    let M:=quotaMachine pr (drawPlan G.records.card ss)
    (M.output G out).toReal=
      markedRun (physicalBlock pr) (fun s ys=>(physicalTail pr s ys out).toReal)
        (ss.map (fun z _=>(requestFraction z.2:ℝ))) (ss.map Prod.fst,pr.start) G.records := by
  intro M
  rw [←actual_marked_output pr ss G.records out]
  let f := fun q : List (Record n)=>(M.read M.start q).bind M.finish
  change ((G.uniformOrder.bind f) out).toReal=_
  rw [PMF.bind_apply,tsum_eq_sum (s:=G.orders) (fun q hq=>show G.uniformOrder q*f q out=0 by
    rw [(G.uniformOrder.apply_eq_zero_iff q).mpr (fun hs=>hq
      ((G.mem_orders q).mpr ((G.uniformOrder_support q).mp hs))),zero_mul])]
  rw [ENNReal.toReal_sum (fun q _=>ENNReal.mul_ne_top (G.uniformOrder.apply_ne_top q) ((f q).apply_ne_top out))]
  simp only [ENNReal.toReal_mul]
  exact UnknownLength.input_order_mean G _

end MatchingPTAS.Resources
