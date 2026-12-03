import MatchingPTAS.ResourceSerialNormalize

/-! Register schedules for fraction reduction. The implementation keeps both
original operands until their common divisor is available, then reuses the
divider for the numerator and the denominator. -/
namespace MatchingPTAS.Resources.Serial
open MatchingPTAS.WeightBlocks

private def finishDivision {w n : ℕ} (z : WithGates (DivisionRow w)) (full : z.result.width = n) :
    WithGates (Word n × Word w) :=
  ⟨(full ▸ z.result.quotient, z.result.remainder), z.gates⟩

def registerDivide {w n : ℕ} (d : Word w) (x : Word n) : WithGates (Word n × Word w) :=
  let z := runDivide d (highBits x) ⟨0,.nil,zero w⟩ 0
  have full : z.result.width = n := by
    simp only [z, division_row_width, high_length, Nat.zero_add]
  finishDivision z full

theorem register_divide {w n : ℕ} (d : Word w) (x : Word n) :
    registerDivide d x = divide d x := by
  unfold registerDivide
  simp only [division_registers]
  rfl

def registerGCD {w : ℕ} : ℕ → Word w → Word w → ℕ → WithGates (Word w)
  | 0, a, _, spent => ⟨a,spent⟩
  | j+1, a, b, spent =>
    let stop := difference (zero w) b
    if stop.result.2 then ⟨a,spent+stop.gates⟩ else
      let z := registerDivide b a
      registerGCD j b z.result.2 (spent+stop.gates+z.gates)

theorem register_gcd {w : ℕ} (j : ℕ) (a b : Word w) (spent : ℕ) :
    registerGCD j a b spent = euclid j a b spent := by
  induction j generalizing a b spent with
  | zero => rfl
  | succ j ih =>
    simp only [registerGCD, euclid, register_divide, ih]
    rfl

def registerNormalize {w : ℕ} (a d : Word w) : WithGates (Word w × Word w) :=
  let g := registerGCD (2*w+1) a d 0
  let x := registerDivide g.result a
  let y := registerDivide g.result d
  ⟨(x.result.1,y.result.1),g.gates+x.gates+y.gates⟩

theorem register_normalize {w : ℕ} (a d : Word w) :
    registerNormalize a d = normalizeWords a d := by
  simp only [registerNormalize, normalizeWords, register_gcd, register_divide]

/-- At any digit of any division, retain the two original operands, the gcd
and the first quotient. The remaining storage is the live divider registers.
The same bound applies after every Euclidean remainder step. -/
theorem normalization_digit_space {w : ℕ} (a d : Word w) (before after : List Bool)
    (split : highBits a = before ++ after) :
    let z := runDivide d before ⟨0,.nil,zero w⟩ 0
    4*w + (w+w+z.result.width+2*w+4*(w+1)+1) ≤ 13*w+5 := by
  have h := division_storage d a before after split
  dsimp only
  omega

end MatchingPTAS.Resources.Serial
