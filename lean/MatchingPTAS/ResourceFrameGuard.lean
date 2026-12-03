import MatchingPTAS.ResourceFrameLayout

/-! # Executable numeric memory guard and its lossless storage decoder -/
namespace MatchingPTAS.Resources
open SamplingDriver
variable {n k cap b w B : ℕ}

def ratOK (w : ℕ) (q : ℚ) : Bool := decide (q.num.natAbs<2^w ∧ q.den<2^w)
def wordsOK (w : ℕ) (z : Vector ℕ n) : Bool := decide (∀i : Fin n,z[i.val]<2^w)
def ratsOK (w : ℕ) (z : Vector ℚ n) : Bool := decide (∀i : Fin n,ratOK w z[i.val]=true)
def snapOK (w : ℕ) (s : State n) := ratsOK w s.total && wordsOK w s.stamp

def qvec (x : Vector ℚ n) (h : ratsOK w x=true) : Vector (NarrowQ w) n :=
  Vector.ofFn (fun j : Fin n=>⟨x[j.val],of_decide_eq_true (p:=x[j.val].num.natAbs<2^w ∧ x[j.val].den<2^w) ((of_decide_eq_true h) j)⟩)

def nvec (x : Vector ℕ n) (h : wordsOK w x=true) : Vector (Fin (2^w)) n :=
  Vector.ofFn (fun j : Fin n=>⟨x[j.val],(of_decide_eq_true h) j⟩)

@[simp] theorem qvec_val (x : Vector ℚ n) (h : ratsOK w x=true) : (qvec x h).map Subtype.val=x := by
  apply Vector.ext;intro i hi;unfold qvec;erw [Vector.getElem_map _ hi,Vector.getElem_ofFn]

@[simp] theorem nvec_val (x : Vector ℕ n) (h : wordsOK w x=true) : (nvec x h).map Fin.val=x := by
  apply Vector.ext;intro i hi;simp [nvec]

def tightSnap (s : State n) (h : snapOK w s=true) : CompactSnap n w :=
  ⟨qvec s.total (Bool.and_eq_true_iff.mp h).1, nvec s.stamp (Bool.and_eq_true_iff.mp h).2,s.byLoad⟩

@[simp] theorem tightSnap_val (s : State n) (h : snapOK w s=true) : restoreSnap (tightSnap s h)=s := by
  cases s;simp [restoreSnap,tightSnap]

structure Slots (n cap : ℕ) where
  kind : Fin (2^3)
  buf : Box (Record n) cap
  prior : State n
  mask : Finset (Fin n)
  x : Vector ℚ n
  y : Vector ℚ n

def fields (s : WorkSlot n cap) : Slots n cap :=
  let nil : Box (Record n) cap := .live [] (by simp)
  let zero := Vector.replicate n (0:ℚ)
  match s with
  | .reference p r=>⟨0,r,p,∅,zero,zero⟩
  | .candidates p t x y=>⟨1,nil,p,t,x,y⟩
  | .degrees p t x y=>⟨2,nil,p,t,x,y⟩
  | .frozen p=>⟨3,nil,p,∅,zero,zero⟩
  | .stopped=>⟨4,nil,⟨zero,Vector.replicate n 0,Vector.replicate n false⟩,∅,zero,zero⟩

def fromFields (s : Slots n cap) : WorkSlot n cap :=
  match s.kind.val with
  | 0=>.reference s.prior s.buf
  | 1=>.candidates s.prior s.mask s.x s.y
  | 2=>.degrees s.prior s.mask s.x s.y
  | 3=>.frozen s.prior
  | _=>.stopped

@[simp] theorem fromFields_eq (s : WorkSlot n cap) : fromFields (fields s)=s := by cases s <;> rfl

def slotsOK (w : ℕ) (s : Slots n cap) := snapOK w s.prior && (ratsOK w s.x && ratsOK w s.y)

def tightWork (f : Slots n cap) (num : slotsOK w f=true) (mem : ∀r∈f.buf.rows,recordBound B r) :
    CompactWork n cap B w :=
  ⟨f.kind, f.buf.tighten mem,tightSnap f.prior (Bool.and_eq_true_iff.mp num).1,f.mask,
   qvec f.x (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp num).2).1,
   qvec f.y (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp num).2).2⟩

theorem tightWork_val (f : Slots n cap) (h : slotsOK w f=true) (mem : ∀r∈f.buf.rows,recordBound B r) :
    restoreWork (tightWork f h mem)=fromFields f := by
  simp only [restoreWork,tightWork,tightSnap_val,qvec_val,Box.forget_tighten,fromFields]
  rfl

def polOK (w : ℕ) : Option (Departure n)→Bool
  | none=>true
  | some x=>decide (x.stages<2^w) && wordsOK w x.stamp

def tightPolicy (p : Option (Departure n)) (h : polOK w p=true) : Option (CompactDeparture n w) :=
  match p with
  | none=>none
  | some x=>some (⟨x.stages,of_decide_eq_true (Bool.and_eq_true_iff.mp h).1⟩,nvec x.stamp (Bool.and_eq_true_iff.mp h).2)

theorem tightPolicy_val (p : Option (Departure n)) (h : polOK w p=true) :
    (tightPolicy p h).map restoreDeparture=p := by
  cases p with
  | none=>rfl
  | some x=>
    obtain ⟨st,ar⟩ := x
    change some (Departure.mk st ((nvec ar (Bool.and_eq_true_iff.mp h).2).map Fin.val))=some (Departure.mk st ar)
    rw [nvec_val]

def isStopped {A : Type*} (z : Box A cap) : Bool := match z with | .stopped=>true | .live _ _=>false

def scratchAlive (s : WorkSlot n cap) : Bool :=
  match s with
  | .reference _ x=>!isStopped x
  | .stopped=>false
  | _=>true

/-- No precision parameter for original records is supplied. Only numerical
register and cap checks can cause rejection. -/
def frameGuard (w : ℕ) (f : Frame n k cap b) : Bool :=
  decide (∀j : Fin k, slotsOK w (fields f.scratch[j.val])=true ∧ polOK w f.policies[j.val]=true ∧
    scratchAlive f.scratch[j.val]=true ∧ isStopped f.boxes[j.val]=false)

def PhysicalBound (B : ℕ) (f : Frame n k cap b) :=
  ∀j : Fin k, (∀r∈f.boxes[j.val].rows,recordBound B r) ∧
    ∀r∈(fields f.scratch[j.val]).buf.rows,recordBound B r

theorem guard_layout (f : Frame n k cap b) (h : frameGuard w f=true) (physical : PhysicalBound B f) :
    Compactable B w f := by
  unfold PhysicalBound at physical
  have checks := of_decide_eq_true h
  let z : CompactFrame n k cap b B w := ⟨f.colors,f.censors,
    Vector.ofFn (fun j=>(f.boxes[j.val]).tighten (physical j).1),
    Vector.ofFn (fun j=>tightPolicy f.policies[j.val] (checks j).2.1),
    Vector.ofFn (fun j=>tightWork (fields f.scratch[j.val]) (checks j).1 (physical j).2)⟩
  refine ⟨z,?_⟩
  have old : (Vector.ofFn (fun j : Fin k=>(f.boxes[j.val]).tighten (physical j).1)).map (Box.map Subtype.val)=f.boxes := by
    apply Vector.ext;intro i hi;erw [Vector.getElem_map _ hi,Vector.getElem_ofFn];exact Box.forget_tighten _ _
  have rules : (Vector.ofFn (fun j : Fin k=>tightPolicy f.policies[j.val] (checks j).2.1)).map (Option.map restoreDeparture)=f.policies := by
    apply Vector.ext;intro i hi;simp [tightPolicy_val]
  have work : (Vector.ofFn (fun j : Fin k=>tightWork (fields f.scratch[j.val]) (checks j).1 (physical j).2)).map restoreWork=f.scratch := by
    apply Vector.ext;intro i hi;simp [tightWork_val]
  cases f;simp only [z,restoreFrame,old,rules,work]

end MatchingPTAS.Resources
