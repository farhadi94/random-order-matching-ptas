import MatchingPTAS.ResourceSerialWord
/-! # Schoolbook multiplication and restoring division on bounded wire arrays -/
namespace MatchingPTAS.Resources.Serial

def zero : (n : ℕ) → Word n
  | 0=>.nil
  | n+1=>.bit false (zero n)

@[simp] theorem val_zero (n : ℕ) : val (zero n)=0 := by
  induction n with | zero=>rfl | succ n ih=>simp [zero,val,bit,ih]

/-- Extend at the high end, using only wires. -/
def widen : {n : ℕ} → Word n → Word (n+1)
  | _, .nil => .bit false .nil
  | _, .bit x xs => .bit x (widen xs)

@[simp] theorem widen_val {n : ℕ} (x : Word n) : val (widen x)=val x := by
  induction x with | nil=>rfl | bit b s h=>simp [widen,val,h]

def pad {m : ℕ} (x : Word m) : (n : ℕ) → Word (m+n)
  | 0=>x
  | n+1=>widen (pad x n)

@[simp] theorem pad_val {m : ℕ} (x : Word m) (n : ℕ) : val (pad x n)=val x := by
  induction n with | zero=>rfl | succ n ih=>simp [pad,ih]

def times {m : ℕ} (x : Word m) : {n : ℕ} → Word n → WithGates (Word (m+n))
  | _, .nil => ⟨zero m,0⟩
  | n+1, .bit b s =>
    let p:=times x s
    let shifted:=Word.bit false p.result
    if b then
      let z:=plus shifted (pad x (n+1)) false
      ⟨z.result.1,p.gates+z.gates⟩
    else ⟨shifted,p.gates⟩

theorem times_spec {m n : ℕ} (x : Word m) (y : Word n) :
    val (times x y).result=val x*val y ∧ (times x y).gates≤5*n*(m+n) := by
  induction y with
  | nil=>simp [times,val]
  | @bit n b s ih =>
    obtain ⟨formula,cost⟩:=ih
    have big : val x*val (.bit b s)<2^(m+(n+1)) := by
      rw [pow_add];exact Nat.mul_lt_mul_of_lt_of_le (val_lt x) (Nat.le_of_lt (val_lt (.bit b s))) (by positivity)
    cases b with
    | false =>
      simp only [times,if_false,val,bit,Bool.false_eq_true,↓reduceIte,zero_add,formula]
      exact ⟨by ring,cost.trans (by nlinarith)⟩
    | true =>
      let a:=plus (Word.bit false (times x s).result) (pad x (n+1)) false
      have eq:=plus_value (Word.bit false (times x s).result) (pad x (n+1)) false
      change val a.result.1+2^(m+(n+1))*bit a.result.2=_ at eq
      simp only [val,pad_val,formula,bit,Bool.false_eq_true,↓reduceIte,zero_add,add_zero] at eq
      have small : 2*(val x*val s)+val x<2^(m+(n+1)) := by
        convert big using 1 <;> simp [val,bit] <;> ring
      have z : a.result.2=false := by
        cases h:a.result.2; rfl
        simp [h,bit] at eq;omega
      have result : val a.result.1=2*(val x*val s)+val x := by simpa [z,bit] using eq
      refine ⟨?_,?_⟩
      · change val a.result.1=val x*val (.bit true s)
        rw [result];simp [val,bit];ring
      · simp only [times,↓reduceIte,plus_gates];nlinarith

def splitTop : {n : ℕ} → Word (n+1) → Word n × Bool
  | 0, .bit x .nil => (.nil,x)
  | n+1, .bit x xs => let p:=splitTop xs;(.bit x p.1,p.2)

theorem split_value {n : ℕ} (x : Word (n+1)) :
    val (splitTop x).1+2^n*bit (splitTop x).2=val x := by
  induction n with
  | zero => cases x with | bit a s => cases s;simp [splitTop,val]
  | succ n ih => cases x with | bit a s =>
      have h:=ih s;simp only [splitTop,val,pow_succ];nlinarith

/-- One long-division digit uses just one subtraction with borrow and wires. -/
def divide {w : ℕ} (d : Word w) : {n : ℕ} → Word n → WithGates (Word n × Word w)
  | _, .nil => ⟨(.nil,zero w),0⟩
  | _, .bit b s =>
    let p:=divide d s
    let raised:=Word.bit b p.result.2
    let t:=difference raised (widen d)
    let r:=if t.result.2 then t.result.1 else raised
    ⟨(.bit t.result.2 p.result.1,(splitTop r).1),p.gates+t.gates⟩

theorem divide_spec {w n : ℕ} (d : Word w) (hd : 0<val d) (x : Word n) :
    val (divide d x).result.1*val d+val (divide d x).result.2=val x ∧
    val (divide d x).result.2<val d ∧ (divide d x).gates=n*(6*(w+1)) := by
  induction x with
  | nil=>simp [divide,val,hd]
  | @bit n b s ih =>
    let p:=divide d s
    let raised:=Word.bit b p.result.2
    let t:=difference raised (widen d)
    let r:=if t.result.2 then t.result.1 else raised
    obtain ⟨eq,small,cost⟩:=ih
    change val p.result.1*val d+val p.result.2=val s at eq
    change val p.result.2<val d at small
    obtain ⟨cmp,sub,tcost⟩:=difference_spec raised (widen d)
    change (t.result.2=true ↔ _) at cmp
    change t.result.2=true → val t.result.1=_ at sub
    have cut:=split_value r
    have byte : bit b≤1 := by cases b <;> decide
    have dsize:=val_lt d
    have hraise : val raised=bit b+2*val p.result.2:=rfl
    have rem : val r<val d ∧ val r+bit t.result.2*val d=val raised := by
      cases f:t.result.2 with
      | false =>
        have less : val raised<val d := by
          by_contra! h;have hv:=cmp.2 (by simpa using h);simp [f] at hv
        simp [r,f,less,bit]
      | true =>
        have pos : val d≤val raised := by simpa using cmp.1 f
        have y:=sub f;rw [widen_val] at y
        simp only [r,f,↓reduceIte,bit,one_mul];omega
    have hhigh : (splitTop r).2=false := by
      cases ht:(splitTop r).2;rfl
      simp [ht,bit] at cut;omega
    have lo : val (splitTop r).1=val r := by simpa [hhigh,bit] using cut
    refine ⟨?_,?_,?_⟩
    · change (bit t.result.2+2*val p.result.1)*val d+val (splitTop r).1=bit b+2*val s
      rw [lo];nlinarith only [eq,rem.2,hraise]
    · change val (splitTop r).1<val d;rw [lo];exact rem.1
    · change (divide d s).gates+(difference raised (widen d)).gates=(n+1)*(6*(w+1))
      rw [cost,tcost];ring

end MatchingPTAS.Resources.Serial
