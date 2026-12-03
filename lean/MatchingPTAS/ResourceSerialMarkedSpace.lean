import MatchingPTAS.ResourceSerialOld

namespace MatchingPTAS.Resources.Serial

def markStep {α} (f:α→WithGates Bool) (done:List α) (x:α) :=
  if (f x).result then x::done else done

/-- The filter has a physical split point after any chosen prefix. Its
only persistent row list is a sublist of the already examined labels;
the current gate array may be overwritten after each row. -/
theorem marked_prefix {α} (f:α→WithGates Bool) (left right : List α) (done : List α) (paid : ℕ) :
    let acc:=left.foldl (markStep f) done
    let before:=(left.map (fun x=>(f x).gates)).sum
    markedRows f (left++right) done paid=markedRows f right acc (paid+before) ∧
    acc.length≤done.length+left.length := by
  induction left generalizing done paid with
  | nil=>simp
  | cons x xs ih=>
    have tail:=ih (markStep f done x) (paid+(f x).gates)
    obtain ⟨v,h⟩:=tail
    change markedRows f ((x::xs)++right) done paid=_ ∧ _
    refine ⟨?_,?_⟩
    · simpa only [List.cons_append,markedRows,List.foldl_cons,markStep,List.map_cons,List.sum_cons,Nat.add_assoc] using v
    · have bound:(markStep f done x).length≤done.length+1:=by unfold markStep;split <;> simp
      simp only [List.foldl_cons,List.length_cons];omega

def maxGate {α} (f:α→WithGates Bool) (xs:List α) := xs.foldl (fun a x=>max a (f x).gates) 0

theorem max_gate {α} (f:α→WithGates Bool) (xs:List α) (H:ℕ) (all:∀x∈xs,(f x).gates≤H) :
    maxGate f xs≤H:=by
  have loop (ys : List α) (a:ℕ) (start:a≤H) (h:∀x∈ys,(f x).gates≤H):
      ys.foldl (fun b x=>max b (f x).gates) a≤H:=by
    induction ys generalizing a with
    | nil=>exact start
    | cons x ys ih=>exact ih _ (max_le start (h _ List.mem_cons_self)) (fun y hy=>h y (List.mem_cons_of_mem _ hy))
  exact loop xs 0 (Nat.zero_le _) all

end MatchingPTAS.Resources.Serial
