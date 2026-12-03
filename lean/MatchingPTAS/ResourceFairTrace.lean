import MatchingPTAS.ResourceFairMachine
import MatchingPTAS.ResourceFairPrefixBits

/-! Streaming evaluation of the bounded fair-word kernels has the
same output law as their complete decision tree. -/
noncomputable section
namespace MatchingPTAS.Resources
variable {J X V : Type} {n k cap b c : ℕ}

private theorem entries_eq (pr : QuotaProgram n J V) (ids : List J) (q : PMF V) :
    evalOps pr q (entryOps ids)=atEntries pr.enter q ids := by
  induction ids generalizing q with
  | nil=>rfl
  | cons i ids ih=>exact ih _

private theorem eval_from (pr : QuotaProgram n J V) (ops : List (Op J (Record n)))
    (q : PMF X) (f : X→PMF V) : evalOps pr (q.bind f) ops=q.bind (fun x=>evalOps pr (f x) ops) := by
  induction ops generalizing f with
  | nil=>rfl
  | cons a ops ih=>cases a <;> simp only [evalOps,PMF.bind_bind] <;> exact ih _

private theorem read_from {α : Type} (M : OnePass n) (xs : List (Record n)) (q : PMF α)
    (f : α→PMF M.State) : M.read (q.bind f) xs=q.bind (fun x=>M.read (f x) xs) := by
  induction xs generalizing f with
  | nil=>rfl
  | cons x xs ih=>simp only [OnePass.read,List.foldl_cons,PMF.bind_bind] at *;exact ih _

private theorem clock_frame (pr : QuotaProgram n J V) (p : PMF V) (pc : ClockPC J)
    (law : PMF (List (J×ℕ))) (xs : List (Record n)) :
    let M:=quotaMachine pr law
    (M.read (p.map (fun x=>(pc,x))) xs).map Prod.snd=evalOps pr p (oneTrace pc xs) := by
  intro M
  induction xs generalizing pc p with
  | nil=>
    change (p.map (fun x=>(pc,x))).map (@Prod.snd (ClockPC J) V)=p
    rw [PMF.map_comp];exact PMF.map_id p
  | cons x xs ih=>
    let a:=afterOne pc
    let raw:=p.bind (fun w=>pr.offer (pc.current.map Prod.fst) w x)
    have next : ((p.map (fun w=>(pc,w))).bind (fun st=>M.step st x))=(atEntries pr.enter raw a.1).map (fun w=>(a.2,w)) := by
      simp only [M,quotaMachine,PMF.bind_map,Function.comp_def,a,raw,PMF.map_bind,←entries_eq,eval_from]
    apply Eq.trans (congrArg (fun state : PMF M.State=>(M.read state xs).map (@Prod.snd (ClockPC J) V)) next)
    apply (ih _ _).trans
    simp only [oneTrace,evalOps,eval_append,entries_eq]
    rfl

private theorem bind_supported {α β : Type} (q : PMF α) (f g : α→PMF β) (ok : ∀i∈q.support,f i=g i) :
    q.bind f=q.bind g := by
  ext y;simp only [PMF.bind_apply];apply tsum_congr;intro i
  by_cases hi:i∈q.support
  · rw [ok i hi]
  · simp [(q.apply_eq_zero_iff i).mpr hi]

/-- This applies also to a biased but supported law of quota plans. -/
theorem complete_clock_frame (pr : QuotaProgram n J V) (q : PMF (List (J×ℕ))) (xs : List (Record n))
    (fits : ∀p∈q.support,(p.map Prod.snd).sum≤xs.length) :
    let M:=quotaMachine pr q
    (M.read M.start xs).map Prod.snd=q.bind (fun p=>evalOps pr pr.start (blockTrace p xs)) := by
  intro M
  change (M.read (q.bind _) xs).map Prod.snd=_
  erw [read_from M xs,PMF.map_bind]
  apply bind_supported;intro p hp
  erw [clock_frame,←entries_eq,←eval_append,clock_trace p xs (fits p hp)]

private theorem ops_fair (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (t : ℕ) (ops : List (Op (Window k) (Record n)))
    (s : Option (Frame n k cap b)) :
    (opsTree code guard ops s).fairLaw t=evalOps (fairProgram code guard colors t) (.pure s) ops := by
  induction ops generalizing s with
  | nil=>rfl
  | cons o ops ih=>
    simp only [opsTree,CoinPlan.fair_lift,CoinPlan.fair_then,ih]
    have fold (q : PMF (Option (Frame n k cap b))) :
        q.bind (fun a=>evalOps (fairProgram code guard colors t) (PMF.pure a) ops)=
          evalOps (fairProgram code guard colors t) q ops := by
      simpa only [PMF.bind_pure] using (eval_from (fairProgram code guard colors t) ops q PMF.pure).symm
    cases o <;> simp only [evalOps,PMF.pure_bind] <;> exact fold _

/-- A single physical input is consumed by the online interpreter. Its final
law equals the completed fair tree whose bit bound is already known. -/
theorem fair_tree_law (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request))
    (t : ℕ) (xs : List (Record n)) :
    let F:=fairCopy code guard colors ss xs.length t
    (physicalTree code guard colors ss xs).fairLaw t=(F.read F.start xs).bind F.finish := by
  intro F
  let pr:=fairProgram code guard colors t
  let q:=fairQuotas xs.length t ss
  let emit:=fun s:Option (Frame n k cap b)=>s.elim ∅ (unpackFrame code)
  have prior : q.support⊆(drawPlan xs.length ss).support := by
    rw [←planTree_law xs.length ss xs.length le_rfl];exact CoinPlan.fair_support ..
  have eq := complete_clock_frame pr q xs (fun p hp=>(drawnPlan_spec ss _ _ (prior hp)).2)
  let dist : PMF (ClockPC (Window k) × Option (Frame n k cap b)):=F.read F.start xs
  change dist.map Prod.snd=_ at eq
  have terminal : (F.read F.start xs).bind F.finish=(dist.map Prod.snd).map emit := by
    rw [PMF.map_comp];rfl
  rw [terminal,eq,PMF.map_bind]
  unfold physicalTree
  erw [CoinPlan.fair_then]
  apply bind_supported q;intro plan hp
  have len : plan.length=ss.length := by simpa using congrArg List.length (drawnPlan_spec ss xs.length plan (prior hp)).1
  simp only [CoinPlan.fair_then,dif_pos len,CoinPlan.fair_lift,CoinPlan.fair_map,ops_fair code guard colors]
  let init:=fun z=>let s:=emptyFrame (cap:=cap) z;if guard s then some s else none
  have start : pr.start=(colors.fairLaw t).bind (PMF.pure ∘ init):=rfl
  rw [start,eval_from,PMF.map_bind]
  rfl

/-- The same per-arrival clock projection on a prefix, without requiring all
drawn blocks to have ended. -/
theorem prefix_clock_frame (pr : QuotaProgram n J V) (q : PMF (List (J×ℕ))) (xs : List (Record n)) :
    let M:=quotaMachine pr q
    (M.read M.start xs).map Prod.snd=q.bind (fun p=>evalOps pr pr.start
      (entryOps (advance p).1 ++oneTrace (advance p).2 xs)) := by
  intro M
  change (M.read (q.bind _) xs).map Prod.snd=_
  erw [read_from M xs,PMF.map_bind]
  apply bind_supported;intro p _
  erw [clock_frame,←entries_eq,←eval_append]

/-- A finite tree for the observable payload after any prefix. Its public
horizon is independent of the number of records presented so far. -/
def prefixTree (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (N : ℕ)
    (xs : List (Record n)) : CoinPlan (Option (Frame n k cap b)) ((xs.length+ss.length)*(k*cap+k)+c+ss.length*N) :=
  (planTree N ss N le_rfl).thenPlan (fun plan=>colors.thenPlan (fun z=>
    if len : plan.length=ss.length then
      let f:=emptyFrame (cap:=cap) z
      (opsTree code guard (prefixOps plan xs) (if guard f then some f else none)).liftTo
        (Nat.mul_le_mul_right _ (by simpa only [len] using prefixOps_length plan xs))
    else .done none))

theorem prefix_tree_law (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (N retry : ℕ)
    (xs : List (Record n)) :
    let M:=fairCopy code guard colors ss N retry
    (prefixTree code guard colors ss N xs).fairLaw retry=(M.read M.start xs).map Prod.snd:=by
  intro M
  let pr:=fairProgram code guard colors retry
  let q:=fairQuotas N retry ss
  have raw:=(prefix_clock_frame pr q xs)
  change (M.read M.start xs).map Prod.snd=q.bind (fun plan=>evalOps pr pr.start (prefixOps plan xs)) at raw
  rw [raw]
  unfold prefixTree
  erw [CoinPlan.fair_then]
  apply bind_supported q;intro plan hp
  have prior : plan∈(drawPlan N ss).support:=by
    rw [←planTree_law N ss N le_rfl]
    exact CoinPlan.fair_support _ _ hp
  have sz : plan.length=ss.length:=by simpa using congrArg List.length (drawnPlan_spec ss N plan prior).1
  simp only [CoinPlan.fair_then,dif_pos sz,CoinPlan.fair_lift,ops_fair code guard colors]
  let init:=fun z=>let f:=emptyFrame (cap:=cap) z;if guard f then some f else none
  have start : pr.start=(colors.fairLaw retry).bind (PMF.pure ∘ init):=rfl
  rw [start,eval_from]
  rfl

/-- Fair probabilities of the actual operation tree, conditional on its supplied frame. -/
theorem frame_operations_fair (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (t : ℕ) (ops : List (Op (Window k) (Record n)))
    (s : Option (Frame n k cap b)) :
    (opsTree code guard ops s).fairLaw t=evalOps (fairProgram code guard colors t) (.pure s) ops :=
  ops_fair code guard colors t ops s

/-- Shared setup evaluates its color law before the ordered window entries. -/
theorem frame_operations_bind (pr : QuotaProgram n J V) (ops : List (Op J (Record n)))
    (q : PMF X) (f : X→PMF V) : evalOps pr (q.bind f) ops=q.bind (fun x=>evalOps pr (f x) ops) :=
  eval_from pr ops q f

theorem frame_boundary_ops (pr : QuotaProgram n J V) (ids : List J) (q : PMF V) :
    evalOps pr q (entryOps ids)=atEntries pr.enter q ids := entries_eq pr ids q

end MatchingPTAS.Resources
