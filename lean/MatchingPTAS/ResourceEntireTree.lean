import MatchingPTAS.ResourceActions
import MatchingPTAS.ResourceCompiledQuotas
import MatchingPTAS.ResourceOutputWindows

/-! # Finite-bit simulation of the complete known-horizon processor -/
namespace MatchingPTAS.Resources
variable {n k cap b c : ℕ}

private theorem block_length {J X : Type} (ss : List (J×ℕ)) (xs : List X) :
    (blockTrace ss xs).length=xs.length+ss.length := by
  induction ss generalizing xs with
  | nil=>simp [blockTrace]
  | cons z ss ih=>
    obtain ⟨j,m⟩:=z
    have eq:=congrArg List.length (List.take_append_drop m xs)
    simp only [List.length_append] at eq
    simp only [blockTrace,List.length_cons,List.length_append,List.length_map,ih];omega

private theorem eval_bind {T J W : Type} (pr : QuotaProgram n J W) (q : PMF T) (f : T→PMF W)
    (ops : List (Op J (Record n))) : evalOps pr (q.bind f) ops=q.bind (fun v=>evalOps pr (f v) ops) := by
  induction ops generalizing f with
  | nil=>rfl
  | cons a ops ih=>cases a <;> simp only [evalOps,PMF.bind_bind] <;> exact ih _

def opsTree (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool) :
    (ops : List (Op (Window k) (Record n)))→Option (Frame n k cap b)→CoinPlan (Option (Frame n k cap b)) (ops.length*(k*cap+k))
  | [],s=>.done s
  | o::ops,s=>((frameAction code guard o s).thenPlan (opsTree code guard ops)).liftTo (by simp [Nat.succ_mul])

theorem opsTree_law (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : PMF (Vector (Finset (Fin n)) b)) (ops : List (Op (Window k) (Record n))) (s : Option (Frame n k cap b)) :
    (opsTree code guard ops s).law=evalOps (copyProgram code colors guard) (.pure s) ops := by
  induction ops generalizing s with
  | nil=>rfl
  | cons o ops ih=>
    simp only [opsTree,CoinPlan.law_lift,CoinPlan.law_then,frameAction_law code guard colors,ih]
    have any (q : PMF (Option (Frame n k cap b))) :
        q.bind (fun a=>evalOps (copyProgram code colors guard) (PMF.pure a) ops)=
          evalOps (copyProgram code colors guard) q ops := by
      have eq := eval_bind (copyProgram code colors guard) q PMF.pure ops
      simpa only [PMF.bind_pure] using eq.symm
    cases o <;> simp only [opKernel,evalOps,PMF.pure_bind] <;> exact any _

def treeBudget (N L k cap c : ℕ) := (N+L)*(k*cap+k)+c+L*N

/-- Evaluation against a fixed stream for the proof. Its online implementation is
the sequential clock machine: the same finite trees can be interpreted one
boundary or one physical record at a time. -/
def physicalTree (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (xs : List (Record n)) :
    CoinPlan (Finset (Edge n)) (treeBudget xs.length ss.length k cap c) :=
  (planTree xs.length ss xs.length le_rfl).thenPlan (fun plan=>
    colors.thenPlan (fun z=>
      if len : plan.length=ss.length then
        let start := emptyFrame (cap:=cap) z
        let ops:=blockTrace plan xs
        ((opsTree code guard ops (if guard start then some start else none)).mapPlan
          (fun s=>s.elim ∅ (unpackFrame code))).liftTo (by simp [ops,block_length,len])
      else .done ∅))

theorem physicalTree_law (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (xs : List (Record n)) :
    let M:=knownCopy code colors.law guard (drawPlan xs.length ss)
    (physicalTree code guard colors ss xs).law=(M.read M.start xs).bind M.finish := by
  intro M
  let pr:=copyProgram code colors.law guard
  change _=((quotaMachine pr _).read (quotaMachine pr _).start xs).bind (quotaMachine pr _).finish
  rw [quota_clock_output]
  unfold physicalTree
  erw [CoinPlan.law_then,planTree_law]
  have select {I O : Type} (q : PMF I) (f h : I→PMF O) (ok : ∀i∈q.support,f i=h i) : q.bind f=q.bind h := by
    ext x;simp only [PMF.bind_apply];apply tsum_congr;intro i
    by_cases hit : i∈q.support
    · rw [ok i hit]
    · simp [(q.apply_eq_zero_iff i).mpr hit]
  apply select
  intro plan valid
  have len : plan.length=ss.length := by simpa using congrArg List.length (drawnPlan_spec ss xs.length plan valid).1
  erw [CoinPlan.law_then]
  simp only [dif_pos len,CoinPlan.law_lift,CoinPlan.law_mapPlan,opsTree_law code guard colors.law]
  let init := fun z=> let s:=emptyFrame (cap:=cap) z; if guard s then some s else none
  have eq : pr.start=colors.law.bind (PMF.pure ∘ init) := rfl
  rw [eq,eval_bind,PMF.bind_bind]
  rfl

/-- The actual output event loses at most one global retry allowance.
This statement applies to arbitrary acceptance tests, hence to feasibility
and approximation together on the same returned matching. -/
theorem physical_timeout (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (xs : List (Record n))
    (event : Finset (Edge n)→Bool) (t : ℕ) :
    let M:=knownCopy code colors.law guard (drawPlan xs.length ss)
    ((((M.read M.start xs).bind M.finish).map event) true).toReal-treeBudget xs.length ss.length k cap c*(1/2:ℝ)^t ≤
      (physicalTree code guard colors ss xs).cappedMean t (fun a=>if event a then 1 else 0) := by
  intro M
  have eq : (physicalTree code guard colors ss xs).law=(M.read M.start xs).bind M.finish := physicalTree_law ..
  rw [←eq];exact full_tree_timeout _ _ _

end MatchingPTAS.Resources
