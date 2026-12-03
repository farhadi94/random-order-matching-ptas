import MatchingPTAS.WeightRouterRegisters

/-! A high-to-low traversal evaluates the multiplication and powering
gates used in the class test with their original gate counts. The
mutable registers are the current product and the carry of a single
addition. -/
namespace MatchingPTAS.WeightBlocks
open Resources.Serial

structure MultiplyRow (m : ℕ) where
  used : ℕ
  acc : Word (m+used)

def productDigit {m : ℕ} (x : Word m) (s : WithGates (MultiplyRow m)) (bit : Bool) : WithGates (MultiplyRow m) :=
  let k:=s.result.used
  let z:=Word.bit false s.result.acc
  if bit then
    let t:=plus z (pad x (k+1)) false
    ⟨⟨k+1,t.result.1⟩,s.gates+t.gates⟩
  else ⟨⟨k+1,z⟩,s.gates⟩

def serialProduct {m : ℕ} (x : Word m) (data : List Bool) :=
  data.foldl (productDigit x) ⟨⟨0,zero m⟩,0⟩

theorem product_registers {m n : ℕ} (x : Word m) (y : Word n) :
    serialProduct x (highBits y) = ⟨⟨n,(times x y).result⟩,(times x y).gates⟩ := by
  induction y with
  | nil => rfl
  | bit b bs ih =>
    change (highBits bs++[b]).foldl _ _=_
    rw [List.foldl_append,show (highBits bs).foldl _ _=_ from ih]
    cases b <;> rfl

theorem product_digit_width {m : ℕ} (x : Word m) (data : List Bool) :
    (serialProduct x data).result.used = data.length := by
  induction data using List.reverseRecOn with
  | nil=>rfl
  | append_singleton q b ih=>
    change ((q++[b]).foldl (productDigit x) _).result.used=_
    rw [List.foldl_append]
    change (productDigit x (serialProduct x q) b).result.used=_
    cases b <;> simp only [productDigit,Bool.false_eq_true,ite_false,if_true,List.length_append,List.length_singleton,ih]

theorem product_prefix_storage {m n : ℕ} (x : Word m) (y : Word n) (a b : List Bool)
    (part:highBits y=a++b) :
    let p:=serialProduct x a
    m+n+(m+p.result.used)+3*(m+p.result.used+1)+1≤5*(m+n)+4 := by
  intro p
  have seq:a.length+b.length=n:=by simpa [part] using high_length y
  have len:p.result.used=a.length:=product_digit_width x a
  omega

def accumulatePower {w : ℕ} (base : Word w) (s : WithGates PowerRow) : WithGates PowerRow :=
  let p:=times s.result.word base
  ⟨⟨s.result.width+w,p.result⟩,s.gates+p.gates⟩

def repeatPower {w : ℕ} (base : Word w) (j : ℕ) :=
  (accumulatePower base)^[j] (⟨⟨1,.bit true .nil⟩,0⟩ : WithGates PowerRow)

theorem powering_schedule {w : ℕ} (base : Word w) (j : ℕ) :
    repeatPower base j=⟨⟨powerWidth w j,(powerWord base j).result⟩,(powerWord base j).gates⟩ := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change (accumulatePower base)^[j+1] _=_
    rw [Function.iterate_succ_apply',show (accumulatePower base)^[j] _=_ from ih]
    rfl

theorem power_storage {w : ℕ} (base : Word w) (j : ℕ) (i : Fin (j+1)) :
    let p:=repeatPower base i.val
    p.gates≤5*j*w*(1+j*w) ∧
      p.result.width + (5*(p.result.width+w)+4) ≤ 6*(1+j*w)+5*w+4 := by
  intro p
  have exactP:=powering_schedule base i.val
  have charge:p.gates=(powerWord base i.val).gates:=congrArg WithGates.gates exactP
  have width:p.result.width=1+i.val*w:=(congrArg (fun s : WithGates PowerRow=>s.result.width) exactP).trans (power_width w i.val)
  have le:i.val≤j:=by omega
  constructor
  · rw [charge];apply (power_word base i.val).2.trans;gcongr
  · have sm:=Nat.mul_le_mul_right w le;rw [width];omega

end MatchingPTAS.WeightBlocks
