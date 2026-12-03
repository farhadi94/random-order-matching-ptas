import MatchingPTAS.TrainingTape
import MatchingPTAS.SamplingCompleteLedger

/-! # Reading every successful physical stage from the finite digit tape -/
noncomputable section
namespace MatchingPTAS.SamplingDriver.TrainingTest
open Finset LoadTransfer Concentration ClockHistory
variable {n m : ℕ} (X : TrainingTest n m)

/-- The later default is used only after the final physical training stage. -/
def marks : (l i : ℕ) → X.Tape l i → ℕ → (Fin m → Option Bool) × (Fin m → Option Bool)
  | 0,_,_,_ => (fun _ => none,fun _ => none)
  | _+1,_,(w,z,_),0 => (fun e => pairMark (w e),fun e => degreeMark (z e))
  | l+1,i,(_,_,tail),k+1 => marks l (i+1) tail k

/-- A globally successful tape bounds both tests at each cursor along the real
recurrence. No test on future arrivals is included in the induction. -/
theorem faults_absent (l i : ℕ) (t : X.Tape l i) (cur : ℕ → Cursor n)
    (pair third : ℕ → Fin m → Option Bool)
    (steps : ∀ j,cur (j+1)=X.successor j (cur j) (pair j) (third j))
    (reads : ∀ k<l, (pair (i+k),third (i+k))=X.marks l i t k)
    (pass : ¬X.deviates l i (cur i) t) :
    ∀ k<l, ¬X.sampleFault (i+k) (cur (i+k)) (pair (i+k)) ∧
      ¬X.thirdFault (i+k) (cur (i+k)) (pair (i+k)) (third (i+k)) := by
  induction l generalizing i with
  | zero => intro k h; omega
  | succ l ih =>
    rcases t with ⟨w,z,tail⟩
    let p := fun e => pairMark (w e)
    let q := fun e => degreeMark (z e)
    have current := reads 0 (by omega)
    change (pair (i+0),third (i+0))=(p,q) at current
    have hp : pair i=p := congrArg Prod.fst current
    have hq : third i=q := congrArg Prod.snd current
    change ¬(X.sampleFault i (cur i) p ∨ X.thirdFault i (cur i) p q ∨ X.deviates l (i+1) (X.successor i (cur i) p q) tail) at pass
    have next : ¬X.deviates l (i+1) (cur (i+1)) tail := by
      rw [steps i,hp,hq]; intro bad; exact pass (Or.inr (Or.inr bad))
    have later (k : ℕ) (hk : k<l) : (pair (i+1+k),third (i+1+k))=X.marks l (i+1) tail k := by
      simpa only [marks,show i+1+k=i+(k+1) by omega] using reads (k+1) (by omega)
    intro k hk
    cases k with
    | zero => simp only [Nat.add_zero,hp,hq]; exact ⟨fun h=>pass (Or.inl h),fun h=>pass (Or.inr (Or.inl h))⟩
    | succ k =>
      have h := ih (i+1) tail later next k (by omega)
      simpa only [show i+1+k = i+(k+1) by omega] using h

theorem observed_trace (S : ℕ) (t : X.Tape S 0) (xs : List (Edge n))
    (pass : ¬X.deviates S 0 ⟨initial n,xs⟩ t)
    (start : X.Admissible 0 ⟨initial n,xs⟩) :
    let pair i := (X.marks S 0 t i).1
    let third i := (X.marks S 0 t i).2
    let cur := trace X.cfg X.reference xs X.code pair third
    (∀ i≤S, X.Admissible i (cur i)) ∧ ∀ i<S,
      ¬X.sampleFault i (cur i) (pair i) ∧ ¬X.thirdFault i (cur i) (pair i) (third i) := by
  intro pair third cur
  have tests (i : ℕ) (hi : i<S) := X.faults_absent S 0 t cur pair third (fun _ => rfl)
    (by intro k _; simp only [Nat.zero_add]; exact Prod.eta _) pass i hi
  have test' (i : ℕ) (hi : i<S) : ¬X.sampleFault i (cur i) (pair i) ∧ ¬X.thirdFault i (cur i) (pair i) (third i) := by
    simpa only [Nat.zero_add] using tests i hi
  refine ⟨?_,test'⟩
  intro i h
  induction i with
  | zero => exact start
  | succ i ih => exact X.successful_next (ih (by omega)) (pair i) (third i) (test' i (by omega)).2

end MatchingPTAS.SamplingDriver.TrainingTest
