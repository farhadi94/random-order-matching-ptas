import MatchingPTAS.WeightRetainedLabels

/-! The final comparison reads only the original rows still in memory.
It reproduces the choice made with original graph weights, including ties. -/
namespace MatchingPTAS.WeightBlocks
open Finset
variable {n : ℕ}

def savedWeight (rows : List (Record n)) (e : Edge n) : ℚ :=
  ((rows.find? (fun r=>decide (r.edge=e))).map Record.weight).getD 0

theorem saved_weight {G : GraphInput n} {rows : List (Record n)}
    (sound : ∀r∈rows,r∈G.records) (e : Edge n) (kept : e∈rowKeys rows) :
    savedWeight rows e=G.w e := by
  induction rows with
  | nil=>simp [rowKeys] at kept
  | cons r rs ih=>
    have src:=(G.mem_records r).mp (sound r (by simp))
    by_cases same:r.edge=e
    · simp [savedWeight,same,src.2]
    · have past : e∈rowKeys rs:=by simpa [rowKeys,Ne.symm same] using kept
      simpa [savedWeight,List.find?_cons,same] using ih (fun x hx=>sound x (List.mem_cons_of_mem _ hx)) past

private theorem argmax_agrees {α : Type} (f g : α → ℚ) (xs : List α)
    (eq : ∀a∈xs,f a=g a) : xs.argmax f=xs.argmax g := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    have tail := ih (fun x hx=>eq x (List.mem_cons_of_mem _ hx))
    rw [List.argmax_cons,List.argmax_cons,tail]
    cases h : xs.argmax g with
    | none=>rfl
    | some b=>
      have bmem:=List.argmax_mem (show b∈xs.argmax g from h)
      simp only [eq a List.mem_cons_self,eq b (List.mem_cons_of_mem _ bmem)]

theorem original_winner_from_rows {b : ℕ} (G : GraphInput n) (p : Packet b n) (rows : List (Record n))
    (sound : ∀r∈rows,r∈G.records)
    (present : ∀M∈choices p.keys (lookup p),∀e∈M,e∈rowKeys rows) :
    originalWinner (savedWeight rows) p=originalWinner G.w p := by
  unfold originalWinner WeightDecoded.heaviest
  apply congrArg (fun m=>Option.getD m ∅)
  apply argmax_agrees
  intro M h
  rcases List.mem_cons.mp h with rfl | member
  · simp [weight]
  · exact Finset.sum_congr rfl (fun e he=>saved_weight sound e (present M member e he))

end MatchingPTAS.WeightBlocks
