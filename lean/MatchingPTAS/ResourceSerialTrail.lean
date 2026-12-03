import MatchingPTAS.ResourceEntireTree
import MatchingPTAS.ResourceSerialTree
import MatchingPTAS.ResourceTraceBudget

/-! # Meter a trajectory of the literal adaptive program
Visited states and consumed tape positions are obtained by interpreting the
same random requests as the controller. A failed bounded retry retains the
bill for the attempted step and terminates. -/
namespace MatchingPTAS.Resources.Serial

structure Trail (A : Type) where
  out : Option A
  next : ℕ

def Trail.after {A B : Type} (x : Trail A) (f : A→ℕ→Trail B) : Trail B :=
  match x.out with | none=>⟨none,x.next⟩ | some a=>f a x.next

def Trail.apply {A B : Type} (f : A→B) (x : Trail A) : Trail B:=⟨x.out.map f,x.next⟩

def trail {A : Type} {N t} (x : CoinPlan A N) (tape : WordTape t) (i : ℕ) : Trail A :=
  match x with
  | .done a=>⟨some a,i⟩
  | .request a d _ _ f=>
    let w:=wordBits d
    match draw a d (2^w) t (tape i w) with
    | none=>⟨none,i+1⟩
    | some b=>trail (f b) tape (i+1)

theorem trail_out {A N t} (x : CoinPlan A N) (tape : WordTape t) (i : ℕ) :
    (trail x tape i).out=tapeResult x tape i := by
  induction x generalizing i with
  | done=>rfl
  | request a d ha hd f ih=>
    cases bit:draw a d (2^wordBits d) t (tape i (wordBits d)) <;> simp only [trail,tapeResult,bit] <;> first | rfl | apply ih

theorem trail_bump {A N t} (x : CoinPlan A N) (tape : WordTape t) (i : ℕ) :
    trail x.bump tape i=trail x tape i := by
  induction x generalizing i with
  | done=>rfl
  | request a d ha hd f ih=>
    simp only [CoinPlan.bump,trail];split <;> first | rfl | apply ih

theorem trail_pad {A N t} (x : CoinPlan A N) (pad : ℕ) (tape : WordTape t) (i : ℕ) :
    trail (x.pad pad) tape i=trail x tape i := by
  induction pad with | zero=>rfl | succ d ih=>rw [CoinPlan.pad,trail_bump,ih]

theorem trail_lift {A N M t} (x : CoinPlan A N) (h : N≤M) (tape : WordTape t) (i : ℕ) :
    trail (x.liftTo h) tape i=trail x tape i := by
  have cast {u v : ℕ} (eq:u=v) (p:CoinPlan A u) : trail (eq ▸ p : CoinPlan A v) tape i=trail p tape i:=by cases eq;rfl
  simp only [CoinPlan.liftTo,cast,trail_pad]

theorem trail_then {A B N M t} (x : CoinPlan A N) (f : A→CoinPlan B M) (tape : WordTape t) (i : ℕ) :
    trail (x.thenPlan f) tape i=(trail x tape i).after (fun a j=>trail (f a) tape j) := by
  induction x generalizing i with
  | done=>simp [CoinPlan.thenPlan,trail,Trail.after,trail_pad]
  | request a d ha hd g ih=>
    simp only [CoinPlan.thenPlan,trail];split <;> first | rfl | apply ih

theorem trail_map {A B N t} (x : CoinPlan A N) (f : A→B) (tape : WordTape t) (i : ℕ) :
    trail (x.mapPlan f) tape i=(trail x tape i).apply f := by
  induction x generalizing i with
  | done=>rfl
  | request a d ha hd g ih=>
    simp only [CoinPlan.mapPlan,trail];split <;> first | rfl | apply ih

variable {n k cap b t : ℕ}
abbrev Operation (n k : ℕ) := Op (Window k) (Record n)

def paidOps (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (tape : WordTape t)
    (pay : Option (Frame n k cap b)→Operation n k→ℕ) :
    List (Operation n k)→Option (Frame n k cap b)→ℕ→ℕ→Trail (Option (Frame n k cap b))×ℕ
  | [],s,i,spent=>(⟨some s,i⟩,spent)
  | o::os,s,i,spent=>
    let bill:=spent+pay s o
    let r:=trail (frameAction code guard o s) tape i
    match r.out with
    | none=>(⟨none,r.next⟩,bill)
    | some state=>paidOps code guard tape pay os state r.next bill

theorem paid_ops (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (tape : WordTape t)
    (pay : Option (Frame n k cap b)→Operation n k→ℕ) (arrival boundary : ℕ)
    (budget : ∀s o,pay s o≤o.cost arrival boundary)
    (ops : List (Operation n k)) (s : Option (Frame n k cap b)) (i spent : ℕ) :
    let z:=paidOps code guard tape pay ops s i spent
    z.1=trail (opsTree code guard ops s) tape i ∧ z.2≤spent+(ops.map (Op.cost arrival boundary)).sum := by
  induction ops generalizing s i spent with
  | nil=>simp [paidOps,opsTree,trail]
  | cons o os ih=>
    let r:=trail (frameAction code guard o s) tape i
    let bill:=spent+pay s o
    have charge:=budget s o
    cases d:r.out with
    | none=>
      simp only [paidOps,opsTree,trail_lift,trail_then,Trail.after,show (trail (frameAction code guard o s) tape i).out=none from d,List.map_cons,List.sum_cons]
      exact ⟨trivial,by omega⟩
    | some a=>
      obtain ⟨eq,c⟩:=ih a r.next bill
      simp only [paidOps,opsTree,trail_lift,trail_then,Trail.after,show (trail (frameAction code guard o s) tape i).out=some a from d,List.map_cons,List.sum_cons]
      exact ⟨eq,c.trans (by dsimp [bill];omega)⟩

end MatchingPTAS.Resources.Serial
