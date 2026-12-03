import MatchingPTAS.TrainingHistory

/-! On an entire tape of window labels, failure means that at least one
actual load update or degree test exceeds its error allowance. Its probability
under independent labels is exactly the stopped first-failure recurrence. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver.TrainingTest
open ClockHistory
open scoped Classical
variable (X : TrainingTest n m)

def Tape : ℕ → ℕ → Type
  | 0,_ => Unit
  | l+1,i => (Fin m → Fin (X.digits i)) × (Fin m → Fin (X.digits i)) × Tape l (i+1)

def tapeMean : (l i : ℕ) → (X.Tape l i → ℝ) → ℝ
  | 0,_,f => f ()
  | l+1,i,f => digitMean m (X.digits i) fun w => digitMean m (X.digits i) fun z =>
      tapeMean l (i+1) (fun tail => f (w,z,tail))

def deviates : (l i : ℕ) → Cursor n → X.Tape l i → Prop
  | 0,_,_,_ => False
  | l+1,i,cur,(w,z,tail) =>
    let p := fun e => pairMark (w e)
    let q := fun e => degreeMark (z e)
    X.sampleFault i cur p ∨ X.thirdFault i cur p q ∨ deviates l (i+1) (X.successor i cur p q) tail

theorem tape_const (l i : ℕ) (c : ℝ) (positive : ∀ j,i≤j → j < i+l → 0 < X.digits j) :
    X.tapeMean l i (fun _ => c)=c := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    have later := ih (i+1) (fun j hj hj' => positive j (by omega) (by omega))
    have pos := positive i le_rfl (by omega)
    simp only [tapeMean,later,digit_const pos]

theorem first_failure_law (l i : ℕ) (cur : Cursor n) (positive : ∀ j,i≤j → j < i+l → 0 < X.digits j) :
    X.tapeMean l i (fun t => if X.deviates l i cur t then 1 else 0)=X.risk l i cur := by
  induction l generalizing i cur with
  | zero => simp [tapeMean,deviates,risk]
  | succ l ih =>
    have later : ∀ j,i+1≤j → j < (i+1)+l → 0 < X.digits j := by
      intro j hj hj';exact positive j (by omega) (by omega)
    have pos := positive i le_rfl (by omega)
    unfold tapeMean risk
    apply congrArg (digitMean m (X.digits i))
    funext w
    let p := fun e => pairMark (w e)
    have simplify (z : Fin m → Fin (X.digits i)) (bad : X.sampleFault i cur p) :
        X.tapeMean l (i+1) (fun tail => if X.deviates (l+1) i cur (w,z,tail) then 1 else 0)=1 := by
      have yes (tail) : X.deviates (l+1) i cur (w,z,tail) := Or.inl bad
      simp only [yes,if_true,X.tape_const l (i+1) 1 later]
    by_cases bad : X.sampleFault i cur p
    · change digitMean m (X.digits i) _ = if X.sampleFault i cur p then 1 else _
      rw [if_pos bad]
      simp_rw [fun z => simplify z bad]
      exact digit_const pos 1
    · change digitMean m (X.digits i) _ = if X.sampleFault i cur p then _ else _
      rw [if_neg bad]
      apply congrArg (digitMean m (X.digits i))
      funext z
      let q := fun e => degreeMark (z e)
      change _ = if X.thirdFault i cur p q then (1:ℝ) else X.risk l (i+1) (X.successor i cur p q)
      by_cases err : X.thirdFault i cur p q
      · have yes (tail) : X.deviates (l+1) i cur (w,z,tail) := Or.inr (Or.inl err)
        simp only [yes,err,if_true,X.tape_const l (i+1) 1 later]
      · have eq (tail) : X.deviates (l+1) i cur (w,z,tail) ↔ X.deviates l (i+1) (X.successor i cur p q) tail := by
          change X.sampleFault i cur p ∨ X.thirdFault i cur p q ∨ _ ↔ _
          simp [bad,err,p,q]
        simp only [eq,err,if_false]
        exact ih (i+1) (X.successor i cur p q) later

end MatchingPTAS.SamplingDriver.TrainingTest
