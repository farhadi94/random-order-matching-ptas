import MatchingPTAS.ResourceSerialArithmetic
import Mathlib.Data.Nat.ModEq
/-! # Explicit two-register long multiplication
Repeatedly dispatch one multiplier bit, update one product register and
double the shifted multiplicand. Both registers have fixed width w and the
recursive call is in tail position. This provides linear arithmetic workspace
when two accumulated original rational sums must be compared. -/
namespace MatchingPTAS.Resources.Serial

private theorem plus_mod {w} (a b : Word w) :
    val (plus a b false).result.1 ≡ val a+val b [MOD 2^w] := by
  have eq:=plus_value a b false
  simp only [bit,Bool.false_eq_true,↓reduceIte,add_zero] at eq
  rw [←eq];exact (Nat.add_mul_mod_self_left _ _ _).symm

structure ProductRegisters (w : ℕ) where
  shifted : Word w
  accum : Word w

def multiplyBits {w} : {j : ℕ}→Word j→ProductRegisters w→ℕ→WithGates (Word w)
  | _, .nil,s,spent=>⟨s.accum,spent⟩
  | _, .bit b bs,s,spent=>
    let shift:=plus s.shifted s.shifted false
    if b then
      let a:=plus s.accum s.shifted false
      multiplyBits bs ⟨shift.result.1,a.result.1⟩ (spent+shift.gates+a.gates)
    else multiplyBits bs ⟨shift.result.1,s.accum⟩ (spent+shift.gates)

theorem multiply_digits {w j} (bs : Word j) (s : ProductRegisters w) (spent : ℕ) :
    val (multiplyBits bs s spent).result ≡ val s.accum+val s.shifted*val bs [MOD 2^w] ∧
    (multiplyBits bs s spent).gates≤spent+j*(10*w) := by
  induction bs generalizing s spent with
  | nil=>simp [multiplyBits,val,Nat.ModEq]
  | bit b bs ih=>
    let x:=plus s.shifted s.shifted false
    let a:=plus s.accum s.shifted false
    have xx:=(plus_mod s.shifted s.shifted).mul_right (val bs)
    have aa:=plus_mod s.accum s.shifted
    cases b
    · obtain ⟨z,c⟩:=ih ⟨x.result.1,s.accum⟩ (spent+x.gates)
      refine ⟨z.trans ?_,c.trans ?_⟩
      · calc
          _ ≡ val s.accum+(val s.shifted+val s.shifted)*val bs [MOD 2^w]:=xx.add_left _
          _ = _:=by simp [val,bit];ring
      · dsimp [x];rw [plus_gates];ring_nf;omega
    · obtain ⟨z,c⟩:=ih ⟨x.result.1,a.result.1⟩ (spent+x.gates+a.gates)
      refine ⟨z.trans ?_,c.trans ?_⟩
      · calc
          _ ≡ val s.accum+val s.shifted+(val s.shifted+val s.shifted)*val bs [MOD 2^w]:=aa.add xx
          _ = _:=by simp [val,bit];ring
      · dsimp [x,a];rw [plus_gates,plus_gates];ring_nf;exact le_rfl

def multiply {m n : ℕ} (x : Word m) (y : Word n) :=
  multiplyBits y ⟨pad x n,zero (m+n)⟩ 0

theorem long_product {m n} (x : Word m) (y : Word n) :
    val (multiply x y).result=val x*val y ∧ (multiply x y).gates≤n*(10*(m+n)) := by
  obtain ⟨eq,c⟩:=multiply_digits y ⟨pad x n,zero (m+n)⟩ 0
  simp only [pad_val,val_zero,zero_add] at eq c
  apply And.intro _ c
  apply eq.eq_of_lt_of_lt (val_lt _)
  rw [pow_add];exact Nat.mul_lt_mul_of_lt_of_le (val_lt x) (Nat.le_of_lt (val_lt y)) (by positivity)

end MatchingPTAS.Resources.Serial
