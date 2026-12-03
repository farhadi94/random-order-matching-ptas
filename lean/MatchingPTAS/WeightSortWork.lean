import MatchingPTAS.WeightMergeSize

/-! Comparison counts for the stable block-tag sort, using the same split
and merge as the final decoder. A quadratic upper bound suffices. -/
namespace MatchingPTAS.WeightBlocks
variable {α : Type} (le : α→α→Bool)

def mergeWork : List α→List α→ℕ
  | [],_ => 0
  | _,[] => 0
  | x::xs,y::ys => 1 + if le x y then mergeWork xs (y::ys) else mergeWork (x::xs) ys

theorem merge_work_le (xs ys : List α) : mergeWork le xs ys≤xs.length+ys.length := by
  induction xs,ys using mergeWork.induct with
  | case1 => simp [mergeWork]
  | case2 => simp [mergeWork]
  | case3 x xs y ys ih jh =>
    rw [mergeWork];split <;> simp_all <;> omega

def sortWork : (xs : List α)→ℕ
  | [] => 0
  | [_] => 0
  | a::b::xs =>
    let parts := List.MergeSort.Internal.splitInTwo ⟨a::b::xs,rfl⟩
    have := parts.1.2
    have := parts.2.2
    sortWork parts.1 + sortWork parts.2 + mergeWork le (parts.1.val.mergeSort le) (parts.2.val.mergeSort le)
termination_by xs => xs.length
decreasing_by all_goals simp_all <;> omega

theorem sort_work_le (xs : List α) : sortWork le xs≤xs.length^2 := by
  induction xs using (measure (fun z : List α => z.length)).wf.induction with
  | h xs prior =>
    cases xs with
    | nil => simp [sortWork]
    | cons a tail =>
      cases tail with
      | nil => simp [sortWork]
      | cons b xs => apply big a b xs prior
where
  big (a b : α) (xs : List α) (prior : ∀ y : List α, y.length < (a::b::xs).length → sortWork le y ≤ y.length^2) : sortWork le (a::b::xs) ≤ (a::b::xs).length^2 := by
    rw [sortWork]
    let pieces := List.MergeSort.Internal.splitInTwo ⟨a::b::xs,rfl⟩
    let l := pieces.1.val.length
    let r := pieces.2.val.length
    change sortWork le pieces.1 + sortWork le pieces.2 + _ ≤ (a::b::xs).length^2
    have m := merge_work_le le (pieces.1.val.mergeSort le) (pieces.2.val.mergeSort le)
    simp only [List.length_mergeSort] at m
    change _ ≤ l+r at m
    have left : l=((a::b::xs).length+1)/2 := pieces.1.2
    have right : r=(a::b::xs).length/2 := pieces.2.2
    have size : (a::b::xs).length=l+r := by omega
    have posL : 1≤l := by simp at left;omega
    have posR : 1≤r := by simp at right;omega
    have ih := prior pieces.1.val (by change l<(a::b::xs).length;omega)
    have jh := prior pieces.2.val (by change r<(a::b::xs).length;omega)
    change sortWork le pieces.1.val ≤ l^2 at ih
    change sortWork le pieces.2.val ≤ r^2 at jh
    have lbound := Nat.mul_le_mul_left l posR
    have rbound := Nat.mul_le_mul_right r posL
    apply le_trans _ (congrArg (fun v : ℕ => v^2) size.symm).le
    change sortWork le pieces.1.val + sortWork le pieces.2.val + mergeWork le (pieces.1.val.mergeSort le) (pieces.2.val.mergeSort le) ≤ (l+r)^2
    nlinarith only [ih,jh,m,lbound,rbound]

end MatchingPTAS.WeightBlocks
