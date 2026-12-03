import MatchingPTAS.ResourceFairPaidPath
import MatchingPTAS.ResourceSerialMarker

/-! On an arrival there are exactly k potential votes. A boundary consumes
exactly one batch for each replayed original row, whose bounded list was
already computed by entry_replay. The address of the next random request
therefore needs no traversal of the abstract coin tree. -/
namespace MatchingPTAS.Resources.Serial
variable {A B E : Type} {N V t n k cap b : ℕ}

theorem next_lift (x : CoinPlan A N) (h : N≤V) (bits : WordTape t) (i : ℕ) :
    fairNext (x.liftTo h) bits i=fairNext x bits i := by
  have z:=congrArg Trail.next (trail_lift x h (repaired bits) i)
  simpa only [repair_path] using z

theorem next_map (x : CoinPlan A N) (f : A→B) (bits : WordTape t) (i : ℕ) :
    fairNext (x.mapPlan f) bits i=fairNext x bits i := by
  have z:=congrArg Trail.next (trail_map x f (repaired bits) i)
  simpa only [repair_path,Trail.apply] using z

theorem counted_step (p : E→A→ℚ) (f : E→A→Bool→A) (xs : List E) (st : A) (bits : WordTape t) (i : ℕ) :
    fairNext (stepTree p f xs st) bits i=i+xs.length := by
  induction xs generalizing st i with
  | nil=>simp [stepTree,fairNext]
  | cons x xs ih=>simp only [stepTree,ratNode,fairNext,ih,List.length_cons];omega

def batchesDue (code : CopyCode n k cap b) (op : Operation n k) (old : Option (Frame n k cap b)) : ℕ :=
  match old,op with
  | none,_=>0
  | some _,.arrival ..=>k
  | some s,.boundary (.mark g)=>(visible code s g).length
  | some s,.boundary (.reference g _)=>((visible code s g).filter (surviving s.censors[g.val])).length
  | _,_=>0

theorem action_cursor (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (op : Operation n k) (old : Option (Frame n k cap b)) (bits : WordTape t) (i : ℕ) :
    fairNext (frameAction code guard op old) bits i=i+batchesDue code op old := by
  cases old with
  | none=>simp [batchesDue,frameAction,fairNext]
  | some s=>
    cases op with
    | arrival j x=>simp [batchesDue,frameAction,next_lift,next_map,voteTree,counted_step]
    | boundary j=>cases j <;> simp [batchesDue,frameAction,next_lift,next_map,entryTree,replayTree,counted_step,fairNext]

end MatchingPTAS.Resources.Serial
