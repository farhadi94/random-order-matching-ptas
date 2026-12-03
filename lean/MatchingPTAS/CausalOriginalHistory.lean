import MatchingPTAS.CausalFullHistory
import MatchingPTAS.CausalFrameLift
import MatchingPTAS.ResourceOutputWindows

/-! A single law of original uniform orders, finite physical clock windows,
color rows, replay samples, training frames and suffix votes. Its EOF
projection is exactly the frame read by the streaming machine. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
variable {n k cap b : ℕ} {J V : Type}

private theorem entries_bind {α : Type} (pr : QuotaProgram n J V) (ids : List J) (q : PMF α) (f : α → PMF V) :
    (q.bind (fun x=>atEntries pr.enter (f x) ids))=atEntries pr.enter (q.bind f) ids := by
  induction ids generalizing f with
  | nil=>rfl
  | cons j ids ih=>simp only [atEntries,PMF.bind_bind];exact ih _

private theorem entries_eq (pr : QuotaProgram n J V) (ids : List J) (q : PMF V) :
    evalOps pr q (entryOps ids)=atEntries pr.enter q ids := by
  induction ids generalizing q with
  | nil=>rfl
  | cons i ids ih=>exact ih _

private theorem fold_frame (pr : QuotaProgram n J V) (q : PMF V) (pc : ClockPC J)
    (law : PMF (List (J×ℕ))) (xs : List (Record n)) :
    let M:=quotaMachine pr law
    (M.read (q.map (fun x=>(pc,x))) xs).map Prod.snd=evalOps pr q (oneTrace pc xs) := by
  intro M
  induction xs generalizing pc q with
  | nil=>
    change (q.map (fun x=>(pc,x))).map (@Prod.snd (ClockPC J) V)=q
    rw [PMF.map_comp];exact PMF.map_id q
  | cons x xs ih=>
    let a:=afterOne pc
    let raw:=q.bind (fun w=>pr.offer (pc.current.map Prod.fst) w x)
    have next : ((q.map (fun w=>(pc,w))).bind (fun st=>M.step st x))=(atEntries pr.enter raw a.1).map (fun w=>(a.2,w)) := by
      simp only [M,quotaMachine,PMF.bind_map,Function.comp_def,a,raw,PMF.map_bind,←entries_bind]
    apply Eq.trans (congrArg (fun state : PMF M.State=>(M.read state xs).map (@Prod.snd (ClockPC J) V)) next)
    apply (ih _ _).trans
    simp only [oneTrace,evalOps,eval_append,entries_eq]
    rfl

private theorem read_bind_at {n : ℕ} {α : Type} (M : OnePass n) (xs : List (Record n)) (q : PMF α)
    (f : α → PMF M.State) : M.read (q.bind f) xs=q.bind (fun x=>M.read (f x) xs) := by
  induction xs generalizing f with
  | nil=>rfl
  | cons x xs ih=>simp only [OnePass.read,List.foldl_cons,PMF.bind_bind] at *;exact ih _

private theorem kernel_on_support {α γ : Type} (q : PMF α) (f g : α → PMF γ)
    (same : ∀v∈q.support,f v=g v) : q.bind f=q.bind g := by
  ext o
  simp only [PMF.bind_apply]
  apply tsum_congr;intro v
  by_cases h : v∈q.support
  · rw [same _ h]
  · simp [(q.apply_eq_zero_iff v).mpr h]

theorem quota_clock_frames (pr : QuotaProgram n J V) (ss : List (J×Request)) (xs : List (Record n)) :
    let law:=drawPlan xs.length ss
    let M:=quotaMachine pr law
    (M.read M.start xs).map Prod.snd=law.bind (fun plan=>evalOps pr pr.start (blockTrace plan xs)) := by
  intro law M
  change (M.read (law.bind _) xs).map Prod.snd=_
  erw [read_bind_at M xs,PMF.map_bind]
  apply kernel_on_support
  intro p hp
  erw [fold_frame,←entries_eq,←eval_append,clock_trace p xs (drawnPlan_spec ss xs.length p hp).2]

structure OriginalHistory (n k cap b : ℕ) where
  order : List (Record n)
  quotas : List (Window k × ℕ)
  history : FullHistory n k cap b

def OriginalHistory.frame (h : OriginalHistory n k cap b) := h.history.current

def originalHistoryLaw (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (ss : List (Window k × Request)) (G : GraphInput n) :
    PMF (OriginalHistory n k cap b) :=
  G.uniformOrder.bind fun xs=>(drawPlan G.records.card ss).bind fun plan=>
    (tracedOps c guard (tracedStart colors guard) (blockTrace plan xs)).map (fun h=>⟨xs,plan,h⟩)

theorem original_joint_projection (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (ss : List (Window k × Request)) (G : GraphInput n) :
    (originalHistoryLaw c colors guard ss G).map OriginalHistory.frame=
      frameLaw c colors guard (drawPlan G.records.card ss) G := by
  unfold originalHistoryLaw frameLaw
  rw [PMF.map_bind]
  apply kernel_on_support
  intro xs hxs
  have counts : xs.length=G.records.card := by
    have perm:=(G.uniformOrder_support _).mp hxs
    simpa using perm.length_eq
  rw [←counts]
  erw [quota_clock_frames (copyProgram c colors guard),PMF.map_bind]
  congr 1;funext plan
  rw [PMF.map_comp]
  change (tracedOps c guard _ (blockTrace plan xs)).map FullHistory.current=_
  rw [traced_ops_project c colors,traced_start_project]

/-- Any clocks, endpoint samples or public bit views extracted from this
one physical trace belong to the very same PMF used by the terminal theorem. -/
theorem original_augmented_law (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (ss : List (Window k × Request)) (G : GraphInput n)
    (extra : OriginalHistory n k cap b → TraceExtras n) :
    let law:=(originalHistoryLaw c colors guard ss G).map (fun t=>liftFrame G t.frame (extra t))
    law.map SampledRun.observed=frameLaw c colors guard (drawPlan G.records.card ss) G :=
  lift_frame_law c colors guard _ G _ OriginalHistory.frame extra (original_joint_projection ..)

end MatchingPTAS.CausalCall
