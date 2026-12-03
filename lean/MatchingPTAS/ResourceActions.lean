import MatchingPTAS.ResourceCompiledLaw
import MatchingPTAS.ResourceWorkBudget
import MatchingPTAS.ResourceClockTrace

/-! # Bounded random-bit kernels for every physical controller operation -/
namespace MatchingPTAS.Resources
variable {n k cap b : ℕ}

def replayTree (p : ℚ) (xs : List (Record n)) : CoinPlan (List (Record n)) xs.length :=
  stepTree (fun _ _=>p) (fun x a z=>if z then x::a else a) xs []
theorem replayTree_law (p : ℚ) (xs : List (Record n)) : (replayTree p xs).law=replayCoins p xs :=
  (step_tree_law ..).trans (execute_replay p xs)

def voteTree (code : CopyCode n k cap b) (s : Frame n k cap b) (x : Record n) : CoinPlan (Vector Bool k) k :=
  let tree:=stepTree (voteProbability (code.candidate s.colors) code.prefixRates s.policies x)
    (voteUpdate (code.candidate s.colors) s.policies x) (List.finRange k) (Vector.replicate k false)
  tree.liftTo (by simp)

theorem voteTree_law (code : CopyCode n k cap b) (s : Frame n k cap b) (x : Record n) :
    (voteTree code s x).law=voteSet (code.candidate s.colors) code.prefixRates s.policies x := by
  rw [voteTree,CoinPlan.law_lift,step_tree_law,execute_votes]

def entryTree (code : CopyCode n k cap b) (w : Window k) (s : Frame n k cap b) : CoinPlan (Frame n k cap b) (k*cap) :=
  match w with
  | .mark g=>
    let xs:=visible code s g
    ((replayTree (code.originalRate g) xs).mapPlan (fun hits=>
      {s with censors:=s.censors.set g.val (killedBy hits)})).liftTo (replay_rows_le code s g).1
  | .reference g i=>
    let xs:=(visible code s g).filter (surviving s.censors[g.val])
    ((replayTree (code.referenceRate g i) xs).mapPlan (fun hits=>
      {s with scratch:=groupMap code g s.scratch (fun _ prior=>replaySlot prior hits)})).liftTo (replay_rows_le code s g).2
  | .candidates g i=>.done {s with scratch:=groupMap code g s.scratch (fun j prior=>
      openCandidates i (code.score s.colors s.censors s.boxes j i) prior)}
  | .degrees g _=>.done {s with scratch:=groupMap code g s.scratch (fun _ prior=>openDegrees prior)}
  | .close g i=>.done {s with scratch:=groupMap code g s.scratch (fun j prior=>completeStage i (code.degreeLimit j i) prior)}
  | .freeze g stages=>
    let rules:=groupMap code g s.policies (fun j _=>frozenStatus s.scratch[j.val] stages)
    let scratch:=groupMap code g s.scratch (fun _ _=>.frozen ⟨Vector.replicate n 0,Vector.replicate n 0,Vector.replicate n false⟩)
    .done {s with policies:=rules,scratch:=scratch}

theorem entryTree_law (code : CopyCode n k cap b) (w : Window k) (s : Frame n k cap b) :
    (entryTree code w s).law=enterWindow code w s := by
  cases w <;> simp only [entryTree,enterWindow,CoinPlan.law_lift,CoinPlan.law_mapPlan,replayTree_law,CoinPlan.law]

def frameAction (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (op : Op (Window k) (Record n)) (s : Option (Frame n k cap b)) :
    CoinPlan (Option (Frame n k cap b)) (k*cap+k) :=
  match s with
  | none=>.done none
  | some s=>match op with
    | .boundary w=>((entryTree code w s).mapPlan (fun f=>if guard f then some f else none)).liftTo (by omega)
    | .arrival w x=>((voteTree code s x).mapPlan (fun a=>let f:=applyPhysical code w s a x
      if guard f then some f else none)).liftTo (by omega)

noncomputable def opKernel {J W : Type} (pr : QuotaProgram n J W) (o : Op J (Record n)) (s : W) : PMF W :=
  match o with
  | .boundary j=>pr.enter j s
  | .arrival j x=>pr.offer j s x

theorem frameAction_law (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : PMF (Vector (Finset (Fin n)) b)) (o : Op (Window k) (Record n)) (s : Option (Frame n k cap b)) :
    (frameAction code guard o s).law=opKernel (copyProgram code colors guard) o s := by
  cases s <;> cases o <;> simp only [frameAction,CoinPlan.law_lift,CoinPlan.law_mapPlan,entryTree_law,
    voteTree_law,opKernel,copyProgram,offerWindow,CoinPlan.law,PMF.map_comp,Function.comp_def]

end MatchingPTAS.Resources
