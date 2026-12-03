import MatchingPTAS.ResourceSerialChoose

/-! A space meter for comparison of two large rational sums. The two
long multiplications run in sequence. Inside each, a new accumulator
and shifted operand overwrite the previous two registers. -/
namespace MatchingPTAS.Resources.Serial

structure GateSpace (A : Type) where
  run : WithGates A
  peak : ℕ

def meterProduct {w : ℕ} : {j : ℕ} → Word j → ProductRegisters w → ℕ → GateSpace (Word w)
  | _, .nil, s, spent => ⟨⟨s.accum,spent⟩,2*w⟩
  | j+1, .bit b tail, s, spent =>
    let shift := plus s.shifted s.shifted false
    let step := if b then
      let add := plus s.accum s.shifted false
      meterProduct tail ⟨shift.result.1,add.result.1⟩ (spent+shift.gates+add.gates)
    else meterProduct tail ⟨shift.result.1,s.accum⟩ (spent+shift.gates)
    ⟨step.run,max step.peak ((j+1)+4*w+3)⟩

theorem meter_product {w j : ℕ} (digits : Word j) (s : ProductRegisters w) (spent : ℕ) :
    (meterProduct digits s spent).run=multiplyBits digits s spent ∧
    (meterProduct digits s spent).peak≤j+4*w+3 := by
  induction digits generalizing s spent with
  | nil => exact ⟨rfl,by simp [meterProduct];omega⟩
  | @bit j b xs ih =>
    cases b
    · let t:=plus s.shifted s.shifted false
      have ⟨same,peak⟩:=ih ⟨t.result.1,s.accum⟩ (spent+t.gates)
      exact ⟨same, max_le (peak.trans (by omega)) le_rfl⟩
    · let t:=plus s.shifted s.shifted false
      let a:=plus s.accum s.shifted false
      have ⟨same,peak⟩:=ih ⟨t.result.1,a.result.1⟩ (spent+t.gates+a.gates)
      exact ⟨same, max_le (peak.trans (by omega)) le_rfl⟩

def measuredProduct {m n : ℕ} (x : Word m) (y : Word n) :=
  meterProduct y ⟨pad x n,zero (m+n)⟩ 0

def measuredCompare (p q : Fraction) : GateSpace Bool :=
  let x := measuredProduct p.num q.den
  let y := measuredProduct p.den q.num
  let c := difference y.run.result x.run.result
  let z := p.width+q.width
  -- Retain the two input fractions, plus the first product during the second.
  -- Subtraction needs both products, room for two word outputs and a carry.
  let live := 2*z + max x.peak (max (z+y.peak) (4*z+3))
  ⟨⟨c.result.2,x.run.gates+y.run.gates+c.gates⟩,live⟩

theorem measured_compare (p q : Fraction) :
    (measuredCompare p q).run=atMost p q ∧ (measuredCompare p q).peak≤8*(p.width+q.width)+3 := by
  obtain ⟨px,hx⟩:=meter_product q.den (⟨pad p.num q.width,zero (p.width+q.width)⟩ : ProductRegisters _) 0
  obtain ⟨py,hy⟩:=meter_product q.num (⟨pad p.den q.width,zero (p.width+q.width)⟩ : ProductRegisters _) 0
  change (measuredProduct p.num q.den).run=multiply p.num q.den at px
  change (measuredProduct p.den q.num).run=multiply p.den q.num at py
  change (measuredProduct p.num q.den).peak≤_ at hx
  change (measuredProduct p.den q.num).peak≤_ at hy
  simp only [measuredCompare,px,py,atMost, true_and]
  omega

end MatchingPTAS.Resources.Serial
