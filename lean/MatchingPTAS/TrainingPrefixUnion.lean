import MatchingPTAS.TrainingPrefixLoss

/-! Union over physical stage starts. At each start the selected set of
eligible edges can be arbitrary given the current state. The event depends
on the future through the fixed final cursor, without ever conditioning on
a successful future test. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver.TrainingTest
open Finset ClockHistory
open scoped Classical
variable (X : TrainingTest n m)

theorem tape_add (l i : ℕ) (f g : X.Tape l i → ℝ) :
    X.tapeMean l i (fun ω => f ω+g ω)=X.tapeMean l i f+X.tapeMean l i g := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih => simp only [tapeMean,ih,digit_add]

def prefixFault (sel : ℕ → Cursor n → Finset (Edge n)) (L : ℕ → Cursor n → ℕ)
    (l i : ℕ) (cur : Cursor n) (t : X.Tape l i) : Prop :=
  L i cur ≤ ((sel i cur ∩ cur.unread.toFinset) \ (X.finalCursor l i cur t).unread.toFinset).card

def prefixDeviates (sel : ℕ → Cursor n → Finset (Edge n)) (L : ℕ → Cursor n → ℕ) :
    (l i : ℕ) → Cursor n → X.Tape l i → Prop
  | 0,_,_,_ => False
  | l+1,i,cur,(w,z,t) => X.prefixFault sel L (l+1) i cur (w,z,t) ∨
      prefixDeviates sel L l (i+1) (X.successor i cur (fun e => pairMark (w e)) (fun e => degreeMark (z e))) t

set_option maxHeartbeats 1200000 in
theorem prefix_union (sel : ℕ → Cursor n → Finset (Edge n)) (L : ℕ → Cursor n → ℕ) (S : ℕ) (slack : ℝ)
    (pos : ∀ i < S,0 < X.digits i) (threshold : ∀ i < S,∀ cur,let A := sel i cur ∩ cur.unread.toFinset
      2*A.card*X.futureRates (S-i) i+slack≤L i cur) :
    ∀ l i, i+l=S → ∀ cur,
      X.tapeMean l i (fun ω => if X.prefixDeviates sel L l i cur ω then 1 else 0) ≤ l*Real.exp (-slack/2) := by
  intro l
  induction l with
  | zero => intro i eq cur;simp [tapeMean,prefixDeviates]
  | succ l ih =>
    intro i eq cur
    let α := Real.exp (-slack/2)
    let A := sel i cur ∩ cur.unread.toFinset
    have hi : i < S := by omega
    have lengths : S-i=l+1 := by omega
    have gate : 2*(A.map X.code).card*X.futureRates (l+1) i+slack≤L i cur := by
      rw [Finset.card_map,←lengths];exact threshold i hi cur
    let one := fun t : X.Tape (l+1) i => if X.prefixFault sel L (l+1) i cur t then (1:ℝ) else 0
    let more := fun t : X.Tape (l+1) i =>
      let p := fun e => pairMark (t.1 e)
      let q := fun e => degreeMark (t.2.1 e)
      if X.prefixDeviates sel L l (i+1) (X.successor i cur p q) t.2.2 then (1:ℝ) else 0
    have a : X.tapeMean (l+1) i one≤α := by
      apply (X.tape_mono (l+1) i one (fun ω => if L i cur≤X.visits (A.map X.code) (l+1) i ω then 1 else 0) ?_).trans
        (X.future_prefix_tail (A.map X.code) (l+1) i (L i cur) slack (fun j _ hj => pos j (by omega)) gate)
      intro t
      have physical := X.original_losses A (l+1) i cur t inter_subset_right
      by_cases f : X.prefixFault sel L (l+1) i cur t
      · simp [one,f,le_trans f physical]
      · simp [one,f];split <;> norm_num
    have b : X.tapeMean (l+1) i more≤l*α := by
      change digitMean m (X.digits i) (fun w => digitMean m (X.digits i) (fun z =>
        X.tapeMean l (i+1) (fun t => more (w,z,t)))) ≤ _
      have inner (w) : digitMean m (X.digits i) (fun z => X.tapeMean l (i+1) (fun t => more (w,z,t)))≤l*α :=
        (digit_mono (fun z => X.tapeMean l (i+1) (fun t => more (w,z,t))) (fun _ => (l:ℝ)*α)
          (fun z => ih (i+1) (by omega) (X.successor i cur (fun e => pairMark (w e)) (fun e => degreeMark (z e))))).trans_eq (digit_const (pos i hi) _)
      exact (digit_mono _ (fun _ => (l:ℝ)*α) inner).trans_eq (digit_const (pos i hi) _)
    have union := X.tape_mono (l+1) i (fun t => if X.prefixDeviates sel L (l+1) i cur t then 1 else 0)
      (fun t => one t+more t) (fun t => by
        obtain ⟨w,z,t⟩ := t
        let bad := X.prefixFault sel L (l+1) i cur (w,z,t)
        let later := X.prefixDeviates sel L l (i+1) (X.successor i cur (fun e => pairMark (w e)) (fun e => degreeMark (z e))) t
        have event : X.prefixDeviates sel L (l+1) i cur (w,z,t) ↔ bad ∨ later := Iff.rfl
        change (if X.prefixDeviates sel L (l+1) i cur (w,z,t) then (1:ℝ) else 0) ≤ (if bad then 1 else 0)+(if later then 1 else 0)
        by_cases h : bad <;> by_cases j : later <;> simp [event,h,j])
    rw [X.tape_add] at union
    exact (union.trans (add_le_add a b)).trans_eq (by dsimp [α];push_cast;ring)

end MatchingPTAS.SamplingDriver.TrainingTest
