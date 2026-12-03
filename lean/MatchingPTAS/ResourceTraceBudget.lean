import MatchingPTAS.ResourceClockTrace
import MatchingPTAS.ResourceWorkBudget

/-! # Physical boundary, randomness and dense-update counts for a complete pass -/
namespace MatchingPTAS.Resources
variable {J X : Type}

def Op.cost (arrival boundary : ℕ) : Op J X→ℕ
  | .boundary _=>boundary
  | .arrival ..=>arrival

private theorem cost_arrivals (j : Option J) (xs : List X) (a b : ℕ) :
    ((xs.map (.arrival j)).map (Op.cost a b)).sum=xs.length*a := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,Op.cost,List.length_cons,Nat.succ_mul,ih];omega

/-- Counts on the actual per-record trace include all admin boundaries,
even if the state has no remaining stream records at the boundary. -/
theorem trace_cost (ss : List (J×ℕ)) (xs : List X) (a b : ℕ) :
    ((blockTrace ss xs).map (Op.cost a b)).sum=xs.length*a+ss.length*b := by
  induction ss generalizing xs with
  | nil=>simpa only [blockTrace,List.length_nil,Nat.zero_mul,Nat.add_zero] using cost_arrivals (J:=J) none xs a b
  | cons z ss ih=>
    obtain ⟨j,m⟩:=z
    simp only [blockTrace,List.map_cons,List.map_append,List.sum_cons,List.sum_append,Op.cost,
      cost_arrivals,ih,List.length_cons,Nat.succ_mul]
    have eq := congrArg List.length (List.take_append_drop m xs)
    simp only [List.length_append] at eq
    have ec := congrArg (·*a) eq
    rw [Nat.add_mul] at ec
    omega

/-- One conditional coin per live rule and original arrival, at most one
coin per prior physical reference row at a boundary, one Bernoulli walk
of length N per random quota, and b public fair colors per vertex. -/
theorem physical_call_budget {n k cap b : ℕ} (code : CopyCode n k cap b)
    (ss : List (Window k×Request)) (xs : List (Record n)) (plan : List (Window k×ℕ))
    (inLaw : plan∈(drawPlan xs.length ss).support)
    (g : Fin k) (s : Frame n k cap b) :
    (visible code s g).length≤k*cap ∧
    ((entryOps (advance plan).1 ++ oneTrace (advance plan).2 xs).map (Op.cost k (k*cap))).sum+
        xs.length*ss.length+n*b = xs.length*k+ss.length*(k*cap)+xs.length*ss.length+n*b := by
  obtain ⟨commands,count⟩:=drawnPlan_spec ss xs.length plan inLaw
  have len : plan.length=ss.length := by simpa using congrArg List.length commands
  exact ⟨(replay_rows_le code s g).1,by rw [clock_trace _ _ count,trace_cost,len]⟩

end MatchingPTAS.Resources
