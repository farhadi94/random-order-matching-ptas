import MatchingPTAS.ResourceFairTrace

/-! Transition laws on a joint clock and frame. Each update uses fresh fair
words conditional on its particular input state. -/
noncomputable section
namespace MatchingPTAS.Resources
variable {n k cap b c : ℕ}

def oneRecordOps (pc : ClockPC (Window k)) (x : Record n) : List (Op (Window k) (Record n)) :=
  .arrival (pc.current.map Prod.fst) x :: entryOps (afterOne pc).1

def nextRegisterTree (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (pc : ClockPC (Window k)) (f : Option (Frame n k cap b)) (x : Record n) :=
  (opsTree code guard (oneRecordOps pc x) f).mapPlan (fun y=>((afterOne pc).2,y))

theorem next_register_law (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request))
    (N t : ℕ) (pc : ClockPC (Window k)) (f : Option (Frame n k cap b)) (x : Record n) :
    (nextRegisterTree code guard pc f x).fairLaw t=(fairCopy code guard colors ss N t).step (pc,f) x :=by
  rw [nextRegisterTree,CoinPlan.fair_map,frame_operations_fair code guard colors]
  simp only [oneRecordOps,evalOps,PMF.pure_bind,frame_boundary_ops];rfl

def initialRegisterTree (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request)) (N : ℕ) :
    CoinPlan (ClockPC (Window k) × Option (Frame n k cap b)) (ss.length*(k*cap+k)+c+ss.length*N) :=
  (planTree N ss N le_rfl).thenPlan (fun plan=>colors.thenPlan (fun rows=>
    if ok : plan.length=ss.length then
      let f:=emptyFrame (cap:=cap) rows
      ((opsTree code guard (entryOps (advance plan).1) (if guard f then some f else none)).mapPlan
        (fun y=>((advance plan).2,y))).liftTo (Nat.mul_le_mul_right _ (by
          simp only [entryOps,List.length_map];have:=advance_budget plan;omega))
    else .done (⟨none,[]⟩,none)))

private theorem bind_on_support {X Y : Type} (q : PMF X) (f g : X→PMF Y)
    (eq : ∀x∈q.support,f x=g x) : q.bind f=q.bind g:=by
  ext y;simp only [PMF.bind_apply];apply tsum_congr;intro x
  by_cases h:x∈q.support
  · rw [eq x h]
  · simp [(q.apply_eq_zero_iff x).mpr h]

theorem initial_register_law (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request))
    (N t : ℕ) : (initialRegisterTree code guard colors ss N).fairLaw t=(fairCopy code guard colors ss N t).start :=by
  let pr:=fairProgram code guard colors t
  let q:=fairQuotas N t ss
  unfold initialRegisterTree
  rw [CoinPlan.fair_then]
  apply bind_on_support q
  intro plan hp
  have prior : plan∈(drawPlan N ss).support:=by
    rw [←planTree_law N ss N le_rfl];exact CoinPlan.fair_support _ _ hp
  have len : plan.length=ss.length:=by simpa using congrArg List.length (drawnPlan_spec ss N plan prior).1
  simp only [CoinPlan.fair_then,dif_pos len,CoinPlan.fair_lift,CoinPlan.fair_map,frame_operations_fair code guard colors]
  let init:=fun z=>let f:=emptyFrame (cap:=cap) z;if guard f then some f else none
  have start : pr.start=(colors.fairLaw t).bind (PMF.pure ∘ init):=rfl
  change _=(atEntries pr.enter pr.start (advance plan).1).map _
  rw [←frame_boundary_ops,start,frame_operations_bind,PMF.map_bind]
  rfl

end MatchingPTAS.Resources
