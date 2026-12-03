import MatchingPTAS.ResourceSerialStageWord
import MatchingPTAS.ResourceCodecs

namespace MatchingPTAS.Resources.Serial

theorem word_value_injective (w : ℕ) : Function.Injective (@val w) := by
  induction w with
  | zero=>intro x y _;cases x;cases y;rfl
  | succ w ih=>
    intro x y e
    cases x with | bit a xs=>
      cases y with | bit b ys=>
        have h:bit a+2*val xs=bit b+2*val ys:=e
        have tails:val xs=val ys:=by cases a <;> cases b <;> simp [bit] at h <;> omega
        have t:=ih tails
        have heads:a=b:=by rw [tails] at h;cases a <;> cases b <;> simp [bit] at *
        cases t;cases heads;rfl

def stackWord (w : ℕ) : Codec (Word w) w where
  put x:=⟨val x,val_lt x⟩
  inj:=fun _ _ h=>word_value_injective w (congrArg Fin.val h)

def accumulatorCodec (w : ℕ) : Codec (Acc w) (w+w) where
  put s:=pack₂ ((stackWord w).put s.positive) ((stackWord w).put s.negative)
  inj:=by
    intro x y h
    obtain ⟨p,n⟩:=pack₂_inj h
    have a: x.positive=y.positive:=(stackWord w).inj p
    have b: x.negative=y.negative:=(stackWord w).inj n
    cases x;cases y;simp_all

structure ScanState (N w : ℕ) where
  remaining : Fin (N+1)
  partialSum : Acc w

def scanInitial (N w : ℕ) : ScanState N w :=⟨Fin.last N,empty w⟩

def scanStep {N w} (jobs : Fin N→WithGates (Bool×Word w)) (s : ScanState N w) :
    WithGates (ScanState N w) :=
  match h:s.remaining.val with
  | 0=>⟨s,0⟩
  | i+1=>
    have hi:i<N:=by have:=s.remaining.isLt;omega
    let term:=jobs ⟨i,hi⟩
    let next:=deposit s.partialSum term.result
    ⟨⟨⟨i,by omega⟩,next.result⟩,term.gates+next.gates⟩

def scanLoop {N w} (jobs : Fin N→WithGates (Bool×Word w)) :
    ℕ→ScanState N w→ℕ→WithGates (ScanState N w)
  | 0,s,paid=>⟨s,paid⟩
  | i+1,s,paid=>let q:=scanStep jobs s;scanLoop jobs i q.result (paid+q.gates)

/-- The native recursive job loop has an iterative implementation holding
only a remaining-position register and two signed subtotals across tuple
calls. Its charge and output agree on every tape of physical jobs. -/
theorem scan_loop {N w} (jobs : Fin N→WithGates (Bool×Word w)) (s : ScanState N w) (paid : ℕ) :
    let it:=scanLoop jobs s.remaining.val s paid
    let spec:=jobScan jobs s.remaining.val (Nat.le_of_lt_succ s.remaining.isLt) s.partialSum paid
    it.result.remaining.val=0 ∧ it.result.partialSum=spec.result ∧ it.gates=spec.gates := by
  have aux (i : ℕ) (s : ScanState N w) (eq:s.remaining.val=i) (paid : ℕ) :
      let it:=scanLoop jobs i s paid
      let spec:=jobScan jobs i (by have:=s.remaining.isLt;omega) s.partialSum paid
      it.result.remaining.val=0 ∧ it.result.partialSum=spec.result ∧ it.gates=spec.gates:=by
    induction i generalizing s paid with
    | zero=>simp [scanLoop,jobScan,eq]
    | succ i ih=>
      obtain ⟨⟨pos,room⟩,a⟩:=s
      change pos=i+1 at eq
      subst pos
      let s : ScanState N w:=⟨⟨i+1,room⟩,a⟩
      let next:=scanStep jobs s
      have size:next.result.remaining.val=i:=by rfl
      obtain ⟨r,x,c⟩:=ih next.result size (paid+next.gates)
      refine ⟨r,?_,?_⟩
      · change (scanLoop jobs i next.result (paid+next.gates)).result.partialSum=_;rw [x]
        simp [s,next,scanStep,jobScan,Nat.add_assoc]
      · change (scanLoop jobs i next.result (paid+next.gates)).gates=_;rw [c]
        simp [s,next,scanStep,jobScan,Nat.add_assoc]
  exact aux s.remaining.val s rfl paid

def scanCodec {N w v} (fits : N<2^v) : Codec (ScanState N w) (v+(w+w)) where
  put s:=pack₂ (⟨s.remaining.val,s.remaining.isLt.trans_le fits⟩:Fin (2^v)) ((accumulatorCodec w).put s.partialSum)
  inj:=by
    intro x y eq
    obtain ⟨i,a⟩:=pack₂_inj eq
    have i':x.remaining=y.remaining:=Fin.ext (congrArg (fun x : Fin (2^v)=>x.val) i)
    have a':x.partialSum=y.partialSum:=(accumulatorCodec w).inj a
    cases x;cases y;simp_all

end MatchingPTAS.Resources.Serial
