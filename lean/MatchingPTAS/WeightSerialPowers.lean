import MatchingPTAS.WeightIntegerPowers
import MatchingPTAS.ResourceSerialCoins

/-! Integer powers in the weight-block router use a word whose width grows
linearly with the exponent. Both the numerator and denominator of a
weight-class threshold are formed by schoolbook multiplication on wires. -/
namespace MatchingPTAS.WeightBlocks
open Resources.Serial

def powerWidth (w : ℕ) : ℕ→ℕ
  | 0=>1
  | k+1=>powerWidth w k+w

theorem power_width (w k : ℕ) : powerWidth w k=1+k*w := by
  induction k with
  | zero=>simp [powerWidth]
  | succ k ih=>simp [powerWidth,ih,Nat.succ_mul,Nat.add_assoc]

def powerWord {w : ℕ} (base : Word w) : (k : ℕ)→WithGates (Word (powerWidth w k))
  | 0=>⟨.bit true .nil,0⟩
  | k+1=>
    let prev:=powerWord base k
    let z:=times prev.result base
    ⟨z.result,prev.gates+z.gates⟩

theorem power_word {w : ℕ} (base : Word w) (k : ℕ) :
    val (powerWord base k).result=val base^k ∧
      (powerWord base k).gates≤5*k*w*(1+k*w) := by
  induction k with
  | zero=>simp [powerWord,val,bit]
  | succ k ih=>
    have op:=times_spec (powerWord base k).result base
    change val (times (powerWord base k).result base).result=_ ∧ _≤_
    rw [op.1,ih.1,pow_succ]
    refine ⟨rfl,?_⟩
    change (powerWord base k).gates+(times (powerWord base k).result base).gates≤_
    have add:=Nat.add_le_add ih.2 op.2
    apply add.trans
    rw [power_width]
    rw [Nat.succ_mul,Nat.mul_succ]
    nlinarith only [Nat.zero_le (k*w*w)]

def thresholdWords (b : ℕ) (e : ℤ) :=
  let w:=powerWidth b e.natAbs
  let p:=powerWord (fromNat b b) e.natAbs
  let one:=fromNat w 1
  let z:=if 0≤e then (p.result,one) else (one,p.result)
  (⟨z,p.gates⟩ : WithGates (Word w × Word w))

theorem threshold_words (b : ℕ) (hb : 0<b) (e : ℤ) :
    let q:=thresholdWords b e
    val q.result.1=(powerPair b hb e).num ∧ val q.result.2=(powerPair b hb e).den ∧
      q.gates≤5*e.natAbs*b*(1+e.natAbs*b) := by
  intro q
  have p:=power_word (fromNat b b) e.natAbs
  rw [fromNat_val b b b.lt_two_pow_self] at p
  have one : val (fromNat (powerWidth b e.natAbs) 1)=1:=by
    apply fromNat_val;rw [power_width];exact Nat.one_lt_two_pow (by omega)
  by_cases pos : 0≤e
  · have a : e.natAbs=e.toNat:=by omega
    simpa [q,thresholdWords,powerPair,pos,p.1,one,a] using p.2
  · have a : e.natAbs=(-e).toNat:=by omega
    simpa [q,thresholdWords,powerPair,pos,p.1,one,a] using p.2

end MatchingPTAS.WeightBlocks
