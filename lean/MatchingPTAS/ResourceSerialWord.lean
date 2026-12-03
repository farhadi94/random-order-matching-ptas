import Mathlib.Tactic

/-! # Bit-serial arithmetic for the controller
A bounded word is a little-endian wire array. The writer on each primitive
gate operation counts actual two-input Boolean gates. Addition and subtraction
share one ripple circuit. Their values and gate bounds hold on every input. -/
namespace MatchingPTAS.Resources.Serial

inductive Word : ℕ → Type
  | nil : Word 0
  | bit {n : ℕ} (head : Bool) (tail : Word n) : Word (n+1)

def bit (b : Bool) : ℕ := if b then 1 else 0

def val : {n : ℕ} → Word n → ℕ
  | _, .nil => 0
  | _, .bit b bs => bit b+2*val bs

theorem val_lt {n : ℕ} (x : Word n) : val x < 2^n := by
  induction x with
  | nil => decide
  | @bit n b bs ih => simp only [val,pow_succ];cases b <;> simp [bit] <;> omega

structure WithGates (α : Type) where
  result : α
  gates : ℕ

def gXor (x y : Bool) : WithGates Bool := ⟨xor x y,1⟩
def gAnd (x y : Bool) : WithGates Bool := ⟨x && y,1⟩
def gOr (x y : Bool) : WithGates Bool := ⟨x || y,1⟩
def gNot (x : Bool) : WithGates Bool := ⟨!x,1⟩

def adder (x y c : Bool) : WithGates (Bool × Bool) :=
  let a := gXor x y
  let s := gXor a.result c
  let b := gAnd x y
  let d := gAnd a.result c
  let carry := gOr b.result d.result
  ⟨(s.result,carry.result),a.gates+s.gates+b.gates+d.gates+carry.gates⟩

theorem adder_value (x y c : Bool) :
    bit (adder x y c).result.1+2*bit (adder x y c).result.2=bit x+bit y+bit c := by
  cases x <;> cases y <;> cases c <;> decide

def plus : {w : ℕ} → Word w → Word w → Bool → WithGates (Word w × Bool)
  | _, .nil, .nil, c => ⟨(.nil,c),0⟩
  | _, .bit x xs, .bit y ys, c =>
    let a:=adder x y c
    let rest:=plus xs ys a.result.2
    ⟨(.bit a.result.1 rest.result.1,rest.result.2),a.gates+rest.gates⟩

theorem plus_value {w : ℕ} (x y : Word w) (c : Bool) :
    val (plus x y c).result.1+2^w*bit (plus x y c).result.2=val x+val y+bit c := by
  induction x generalizing c with
  | nil => cases y;simp [plus,val]
  | @bit n a as ih =>
    cases y with
    | bit b bs =>
      have h:=ih bs (adder a b c).result.2
      have one:=adder_value a b c
      simp only [plus,val,pow_succ]
      nlinarith only [h,one]

theorem plus_gates {w : ℕ} (x y : Word w) (c : Bool) : (plus x y c).gates=5*w := by
  induction x generalizing c with
  | nil => cases y;rfl
  | bit a as ih => cases y with | bit b bs =>
      simp only [plus,ih];change 5+5*_=5*(_+1);omega

def complement : {w : ℕ} → Word w → WithGates (Word w)
  | _, .nil => ⟨.nil,0⟩
  | _, .bit b bs =>
    let x:=gNot b
    let rest:=complement bs
    ⟨.bit x.result rest.result,x.gates+rest.gates⟩

theorem complement_spec {w : ℕ} (x : Word w) :
    val (complement x).result + val x + 1=2^w ∧ (complement x).gates=w := by
  induction x with
  | nil => decide
  | @bit n b bs ih =>
    obtain ⟨ih,ih'⟩:=ih
    cases b <;> simp [complement,val,gNot,bit,pow_succ,ih'] <;> omega

def difference {w : ℕ} (x y : Word w) : WithGates (Word w × Bool) :=
  let t:=complement y
  let a:=plus x t.result true
  ⟨a.result,t.gates+a.gates⟩

/-- The final carry is the comparison. The low word is the ordinary difference
whenever the input subtraction succeeds, and this uses exactly 6w gates. -/
theorem difference_spec {w : ℕ} (x y : Word w) :
    ((difference x y).result.2=true ↔ val y≤val x) ∧
    ((difference x y).result.2=true → val (difference x y).result.1=val x-val y) ∧
    (difference x y).gates=6*w := by
  obtain ⟨comp,cost⟩:=complement_spec y
  have h:=plus_value x (complement y).result true
  change val (difference x y).result.1+2^w*bit (difference x y).result.2=
    val x+val (complement y).result+1 at h
  have low:=val_lt (difference x y).result.1
  have gates : (difference x y).gates=6*w := by simp only [difference,cost,plus_gates];omega
  cases eq : (difference x y).result.2 <;> simp [eq,bit] at h ⊢ <;> omega

end MatchingPTAS.Resources.Serial
