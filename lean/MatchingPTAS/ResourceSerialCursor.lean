import MatchingPTAS.ResourcePatterns
import MatchingPTAS.ResourceSerialWord
/-! # An actual bit-serial implementation of the signed estimator accumulator
Positive and negative terms are stored in separate registers. Neither can
overflow if the number of terms times their common magnitude fits the register.
The following programs execute one ripple addition per actual tuple position. -/
namespace MatchingPTAS.Resources.Serial

structure Acc (w : ℕ) where
  positive : Word w
  negative : Word w

def signed {w} (s : Acc w) : ℤ := (val s.positive:ℤ)-(val s.negative:ℤ)
def used {w} (s : Acc w) : ℕ := val s.positive+val s.negative
def termValue {w} (e : Bool × Word w) : ℤ := if e.1 then -(val e.2:ℤ) else (val e.2:ℤ)

def deposit {w} (s : Acc w) (e : Bool × Word w) : WithGates (Acc w) :=
  if e.1 then
    let a:=plus e.2 s.negative false
    ⟨⟨s.positive,a.result.1⟩,a.gates⟩
  else
    let a:=plus e.2 s.positive false
    ⟨⟨a.result.1,s.negative⟩,a.gates⟩

theorem noCarry {w} (a b : Word w) (size : val a+val b<2^w) :
    val (plus a b false).result.1=val a+val b := by
  have h:=plus_value a b false
  have eq:(plus a b false).result.2=false:=by
    cases ec:(plus a b false).result.2;rfl
    simp [ec,bit] at h;omega
  simpa [eq,bit] using h

theorem deposit_spec {w} (s : Acc w) (e : Bool × Word w) (space : used s+val e.2<2^w) :
    used (deposit s e).result=used s+val e.2 ∧
    signed (deposit s e).result=signed s+termValue e ∧ (deposit s e).gates=5*w := by
  obtain ⟨b,x⟩:=e
  change val s.positive+val s.negative+val x<2^w at space
  have p : val x+val s.positive<2^w:=by omega
  have n : val x+val s.negative<2^w:=by omega
  cases b <;> simp [deposit,used,signed,termValue,noCarry _ _ p,noCarry _ _ n,plus_gates] <;> omega

def runTerms {w N : ℕ} (terms : Fin N → Bool × Word w) (i : ℕ) (hi : i≤N) (s : Acc w) : WithGates (Acc w) :=
  match i with
  | 0=>⟨s,0⟩
  | i+1=>
    let e:=deposit s (terms ⟨i,hi⟩)
    let t:=runTerms terms i (by omega) e.result
    ⟨t.result,e.gates+t.gates⟩

/-- The returned signed integer is the value of the paper's actual descending
tuple cursor. At every visited call the total magnitude bound is preserved.
Arithmetic work is exactly 5wi Boolean gates on this sequential path. -/
theorem runTerms_spec {w N : ℕ} (terms : Fin N → Bool × Word w) (H : ℕ)
    (bounded : ∀j,val (terms j).2≤H) (i : ℕ) (hi : i≤N) (s : Acc w)
    (space : used s+i*H<2^w) :
    signed (runTerms terms i hi s).result=
      Resources.scan (termValue ∘ terms) i hi (signed s) ∧
    used (runTerms terms i hi s).result≤used s+i*H ∧
    (runTerms terms i hi s).gates=i*(5*w) := by
  induction i generalizing s with
  | zero=>simp [runTerms,Resources.scan]
  | succ i ih=>
    let j : Fin N:=⟨i,hi⟩
    have inc:=bounded j
    have one : used s+val (terms j).2<2^w:=by rw [Nat.succ_mul] at space;omega
    obtain ⟨uz,sz,gz⟩:=deposit_spec s (terms j) one
    have rest : used (deposit s (terms j)).result+i*H<2^w:=by
      rw [uz];rw [Nat.succ_mul] at space;omega
    obtain ⟨v,b,g⟩:=ih (by omega) (deposit s (terms j)).result rest
    change signed (runTerms terms i _ (deposit s (terms j)).result).result=_ ∧
      used (runTerms terms i _ (deposit s (terms j)).result).result≤_ ∧
      (deposit s (terms j)).gates+(runTerms terms i _ (deposit s (terms j)).result).gates=_
    refine ⟨?_,?_,?_⟩
    · rw [v,sz];rfl
    · rw [uz] at b;rw [Nat.succ_mul];omega
    · rw [gz,g];ring

/-- The evaluated loop passes its meter forward. Its call is in tail
position, and no stack of earlier tuples or accumulators is retained. -/
def cursor {w N : ℕ} (terms : Fin N → Bool × Word w) (i : ℕ) (hi : i≤N) (s : Acc w) (spent : ℕ) :
    WithGates (Acc w) :=
  match i with
  | 0=>⟨s,spent⟩
  | i+1=>
    let e:=deposit s (terms ⟨i,hi⟩)
    cursor terms i (by omega) e.result (spent+e.gates)

theorem cursor_run {w N : ℕ} (terms : Fin N → Bool × Word w) (i : ℕ) (hi : i≤N) (s : Acc w) (spent : ℕ) :
    (cursor terms i hi s spent).result=(runTerms terms i hi s).result ∧
    (cursor terms i hi s spent).gates=spent+(runTerms terms i hi s).gates := by
  induction i generalizing s spent with
  | zero=>simp [cursor,runTerms]
  | succ i ih=>
    specialize ih (by omega) (deposit s (terms ⟨i,hi⟩)).result (spent+(deposit s (terms ⟨i,hi⟩)).gates)
    simpa only [cursor,runTerms,Nat.add_assoc] using ih

end MatchingPTAS.Resources.Serial
