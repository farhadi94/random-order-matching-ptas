import MatchingPTAS.WeightSerialRound
import MatchingPTAS.WeightBlockAssembly

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightPrecision

def offerWords {u : ℕ} (b : ℕ) (k : Key b) (z : Word u) :=
  let P:=thresholdWords b (exponent k)
  let a:=multiply z P.result.1
  let d:=multiply (fromNat b b) P.result.2
  (⟨(a.result,d.result),P.gates+a.gates+d.gates⟩ : WithGates (Word (u+powerWidth b (exponent k).natAbs) × Word (b+powerWidth b (exponent k).natAbs)))

def offerGates (b u j : ℕ) :=
  let t:=1+j*b
  5*j*b*t+t*(10*(u+t))+t*(10*(b+t))

theorem offer_words {u : ℕ} (b : ℕ) (hb : 0<b) (k : Key b) (z : Word u) :
    let F:=labelPair b hb k (val z)
    let p:=offerWords b k z
    val p.result.1=F.num ∧ val p.result.2=F.den ∧ p.gates≤offerGates b u (exponent k).natAbs := by
  intro F p
  let P:=thresholdWords b (exponent k)
  let a:=multiply z P.result.1
  let d:=multiply (fromNat b b) P.result.2
  have pr:=threshold_words b hb (exponent k)
  have first:=long_product z P.result.1
  have second:=long_product (fromNat b b) P.result.2
  rw [fromNat_val b b b.lt_two_pow_self] at second
  refine ⟨first.1.trans (congrArg (val z*·) pr.1),second.1.trans (congrArg (b*·) pr.2.1),?_⟩
  have pg : P.gates≤5*(exponent k).natAbs*b*(1+(exponent k).natAbs*b):=pr.2.2
  have ag : a.gates≤powerWidth b (exponent k).natAbs*(10*(u+powerWidth b (exponent k).natAbs)):=first.2
  have dg : d.gates≤powerWidth b (exponent k).natAbs*(10*(b+powerWidth b (exponent k).natAbs)):=second.2
  conv_rhs at ag => rw [power_width]
  conv_rhs at dg => rw [power_width]
  change P.gates+a.gates+d.gates≤_
  exact Nat.add_le_add (Nat.add_le_add pg ag) dg

theorem offered_value {n u : ℕ} (b : ℕ) (hb : 1<b) (k : Key b) (x : Record n) (z : Word u) (weighted : x.weight=val z) :
    let p:=offerWords b k z
    (val p.result.1:ℚ)/(val p.result.2:ℚ)=(rescale b hb k x).weight := by
  intro p
  obtain ⟨a,d,_⟩:=offer_words b (by omega) k z
  rw [show val p.result.1=_ from a,show val p.result.2=_ from d]
  exact labelPair_weight hb k x _ weighted

end MatchingPTAS.WeightBlocks
