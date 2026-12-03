import MatchingPTAS.ResourceSerialCoins

/-! # Fixed public finite lookup circuits
Recipes can use a precomputed circuit of constant size for fixed-width numerical
transitions. Every gate in its application is counted; the table construction
depends on the public recipe only and can be performed before the stream. -/
namespace MatchingPTAS.Resources.Serial

def muxBit (c x y : Bool) : WithGates Bool :=
  let nc:=gNot c
  let a:=gAnd c x
  let b:=gAnd nc.result y
  let r:=gOr a.result b.result
  ⟨r.result,nc.gates+a.gates+b.gates+r.gates⟩

def muxWord (c : Bool) : {w : ℕ}→Word w→Word w→WithGates (Word w)
  | _,.nil,.nil=>⟨.nil,0⟩
  | _,.bit x xs,.bit y ys=>
    let h:=muxBit c x y
    let t:=muxWord c xs ys
    ⟨.bit h.result t.result,h.gates+t.gates⟩

theorem muxWord_exact {w : ℕ} (c : Bool) (x y : Word w) :
    (muxWord c x y).result=(if c then x else y) ∧ (muxWord c x y).gates=4*w := by
  induction x with
  | nil=>cases y;cases c <;> simp [muxWord]
  | @bit w a as ih=>cases y with | bit b bs=>
    obtain ⟨val,cost⟩:=ih bs
    cases c <;> simp_all [muxWord,muxBit,gAnd,gOr,gNot,Nat.mul_succ] <;> omega

inductive ROM (o : ℕ) : ℕ→Type
  | leaf (out : Word o) : ROM o 0
  | fork {n : ℕ} (lo hi : ROM o n) : ROM o (n+1)

def makeROM {o : ℕ} : (w : ℕ)→(Word w→Word o)→ROM o w
  | 0,f=>.leaf (f .nil)
  | w+1,f=>.fork (makeROM w (fun x=>f (.bit false x))) (makeROM w (fun x=>f (.bit true x)))

def readROM {o : ℕ} : {w : ℕ}→ROM o w→Word w→WithGates (Word o)
  | _,.leaf out,.nil=>⟨out,0⟩
  | _,.fork lo hi,.bit b x=>
    let l:=readROM lo x
    let h:=readROM hi x
    let out:=muxWord b h.result l.result
    ⟨out.result,l.gates+h.gates+out.gates⟩

theorem rom_exact {o w : ℕ} (f : Word w→Word o) (x : Word w) :
    let y:=readROM (makeROM w f) x
    y.result=f x ∧ y.gates+4*o=2^w*(4*o) := by
  induction x with
  | nil=>simp [readROM,makeROM]
  | @bit n h xs ih=>
    let l:=readROM (makeROM n (fun x=>f (.bit false x))) xs
    let r:=readROM (makeROM n (fun x=>f (.bit true x))) xs
    obtain ⟨el,al⟩:=ih (fun x=>f (.bit false x))
    obtain ⟨er,ar⟩:=ih (fun x=>f (.bit true x))
    change l.result=_ at el;change r.result=_ at er
    change l.gates+_= _ at al;change r.gates+_= _ at ar
    obtain ⟨out,cost⟩:=muxWord_exact h r.result l.result
    change (muxWord h r.result l.result).result=_ ∧ l.gates+r.gates+(muxWord h r.result l.result).gates+_=_
    constructor
    · rw [out,el,er];cases h <;> rfl
    · rw [cost,pow_succ];nlinarith only [al,ar]

/-- Wire-level pairing of a short tuple. The table's inverse only occurs
during public compilation. -/
def join : {a : ℕ}→Word a→Word b→Word (b+a)
  | _,.nil,y=>y
  | _,.bit x xs,y=>.bit x (join xs y)

def splitWord (b : ℕ) : (a : ℕ)→Word (b+a)→Word a × Word b
  | 0,x=>(.nil,x)
  | a+1,.bit h t=>let s:=splitWord b a t;(.bit h s.1,s.2)

theorem split_join (x : Word a) (y : Word b) : splitWord b a (join x y)=(x,y) := by
  induction x with
  | nil=>rfl
  | bit h t ih=>simp [splitWord,join,ih]

def rom3 {w o} (f : ℕ→ℕ→ℕ→ℕ) : ROM o ((w+w)+w) :=
  makeROM _ (fun key=>let a:=splitWord (w+w) w key;let b:=splitWord w w a.2
                      fromNat o (f (val a.1) (val b.1) (val b.2)))

theorem rom_three {w o} (f : ℕ→ℕ→ℕ→ℕ) (x y z : Word w) (fit : f (val x) (val y) (val z)<2^o) :
    let job:=readROM (rom3 (o:=o) f) (join x (join y z))
    val job.result=f (val x) (val y) (val z) ∧ job.gates≤2^((w+w)+w)*(4*o) := by
  have h:=rom_exact (fun key=>let a:=splitWord (w+w) w key;let b:=splitWord w w a.2
                             fromNat o (f (val a.1) (val b.1) (val b.2))) (join x (join y z))
  change _ ∧ _ at h
  exact ⟨by simpa [rom3,split_join,fromNat_val _ _ fit] using congrArg val h.1,by unfold rom3;omega⟩

end MatchingPTAS.Resources.Serial
