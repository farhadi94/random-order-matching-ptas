import MatchingPTAS.SamplingTapeCertificate
import MatchingPTAS.TrainingPrefixLoss

/-! # The same original suffix in the clock estimate and the matching bound -/
noncomputable section
namespace MatchingPTAS.SamplingDriver.TrainingTest
open Finset LoadTransfer Concentration ClockHistory
variable {n m : ℕ} (X : TrainingTest n m)

theorem finalCursor_marks (l i : ℕ) (t : X.Tape l i) (cur : ℕ → Cursor n) (p q : ℕ → Fin m → Option Bool)
    (steps : ∀ k,cur (k+1)=X.successor k (cur k) (p k) (q k))
    (reads : ∀ k<l,(p (i+k),q (i+k))=X.marks l i t k) :
    X.finalCursor l i (cur i) t=cur (i+l) := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    obtain ⟨w,z,t⟩ := t
    let a := fun e=>pairMark (w e)
    let b := fun e=>degreeMark (z e)
    have head := reads 0 (by omega)
    change (p i,q i)=(a,b) at head
    have hp : p i=a := congrArg Prod.fst head
    have hq : q i=b := congrArg Prod.snd head
    have tail (k : ℕ) (hk : k<l) : (p (i+1+k),q (i+1+k))=X.marks l (i+1) t k := by
      simpa only [marks,show i+1+k=i+(k+1) by omega] using reads (k+1) (by omega)
    change X.finalCursor l (i+1) (X.successor i (cur i) a b) t=_
    rw [←hp,←hq,←steps i,ih _ _ tail]; congr 1; omega

end MatchingPTAS.SamplingDriver.TrainingTest

namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver
variable {n m : ℕ}

theorem final_data (X : TrainingTest n m) (S : ℕ) (t : X.Tape S 0) (xs : List (Edge n)) :
    X.finalCursor S 0 ⟨initial n,xs⟩ t=(tapeData X S t xs).cur S := by
  let y := tapeData X S t xs
  have eq := X.finalCursor_marks S 0 t y.cur y.pair y.third (fun _=>rfl)
    (by intro k _;simp only [Nat.zero_add];rfl)
  have first : y.cur 0=⟨initial n,xs⟩ := rfl
  rw [first,Nat.zero_add] at eq; exact eq

end MatchingPTAS.Acquisition
