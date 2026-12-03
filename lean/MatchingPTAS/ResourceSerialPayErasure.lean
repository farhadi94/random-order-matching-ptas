import MatchingPTAS.ResourceSerialPaidSource

namespace MatchingPTAS.Resources.Serial
variable {n k cap b c r : ℕ}

theorem erase_ops (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (tape : WordTape r)
    (pay : Option (Frame n k cap b)→Operation n k→ℕ) (ops : List (Operation n k))
    (s : Option (Frame n k cap b)) (visit spent : ℕ) :
    (paidOps code guard tape pay ops s visit spent).1=trail (opsTree code guard ops s) tape visit := by
  induction ops generalizing s visit spent with
  | nil=>rfl
  | cons o os ih=>
    simp only [paidOps,opsTree,trail_lift,trail_then,Trail.after]
    cases step:(trail (frameAction code guard o s) tape visit).out with
    | none=>rfl
    | some z=>apply ih

theorem paid_physical_eq (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request))
    (xs : List (Record n)) (tape : WordTape r) (pay : Option (Frame n k cap b)→Operation n k→ℕ) (eof : Frame n k cap b→ℕ) :
    (paidPhysical code guard colors ss xs tape pay eof).1=trail (physicalTree code guard colors ss xs) tape 0 := by
  have after {A B : Type} (u : Trail A) (f : A→ℕ→Trail B×ℕ) (g : A→ℕ→Trail B) (same : ∀a j,(f a j).1=g a j) :
      (paidBind u f).1=u.after g:=by
    cases e:u.out with
    | none=>simp [paidBind,Trail.after,e]
    | some a=>simpa only [paidBind,Trail.after,e] using same a u.next
  unfold paidPhysical physicalTree treeBudget
  erw [trail_then];apply after;intro plan j
  erw [trail_then];apply after;intro z i
  by_cases h:plan.length=ss.length
  · simp only [paidBody,if_pos h,dif_pos h,trail_lift,trail_map,erase_ops]
  · simp [paidBody,h,trail]

end MatchingPTAS.Resources.Serial
