import MatchingPTAS.WeightSerialPowers

/-! The comparison used by the online class router is a cross-product
comparison on the input numerator and denominator. Its gate count is
polynomial in the input precision and class exponent, including power
construction. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial

def powerBelow {B : ℕ} (b : ℕ) (e : ℤ) (num den : Word B) : WithGates Bool :=
  let p:=thresholdWords b e
  let lhs:=times den p.result.1
  let rhs:=times num p.result.2
  let diff:=difference rhs.result lhs.result
  ⟨diff.result.2,p.gates+lhs.gates+rhs.gates+diff.gates⟩

theorem power_below {B : ℕ} (b : ℕ) (hb : 0<b) (e : ℤ) (num den : Word B) (positive : 0<val den) :
    let w:=powerWidth b e.natAbs
    let cmp:=powerBelow b e num den
    (cmp.result=true ↔ (b:ℚ)^e≤(val num:ℚ)/(val den:ℚ)) ∧
      cmp.gates≤5*e.natAbs*b*(1+e.natAbs*b)+2*(5*w*(B+w))+6*(B+w) := by
  intro w cmp
  let p:=thresholdWords b e
  let lhs:=times den p.result.1
  let rhs:=times num p.result.2
  have pow:=threshold_words b hb e
  have left:=times_spec den p.result.1
  have right:=times_spec num p.result.2
  have sub:=difference_spec rhs.result lhs.result
  constructor
  · change (difference rhs.result lhs.result).result.2=true ↔ _
    rw [sub.1,show val lhs.result=val den*val p.result.1 from left.1,
      show val rhs.result=val num*val p.result.2 from right.1]
    change val den*val (thresholdWords b e).result.1≤val num*val (thresholdWords b e).result.2 ↔ _
    rw [pow.1,pow.2.1,←powerPair_value b hb e]
    unfold WeightPrecision.Fraction.val
    rw [div_le_div_iff₀ (by exact_mod_cast (powerPair b hb e).positiveDen) (by exact_mod_cast positive)]
    exact_mod_cast (show val den*(powerPair b hb e).num≤val num*(powerPair b hb e).den ↔
      (powerPair b hb e).num*val den≤val num*(powerPair b hb e).den by rw [Nat.mul_comm (val den)])
  · change p.gates+lhs.gates+rhs.gates+(difference rhs.result lhs.result).gates≤_
    rw [sub.2.2]
    have pg : p.gates≤5*e.natAbs*b*(1+e.natAbs*b):=pow.2.2
    have lg : lhs.gates≤5*w*(B+w):=left.2
    have rg : rhs.gates≤5*w*(B+w):=right.2
    omega

theorem original_comparison (b : ℕ) (hb : 0<b) (x : Record n) (e : ℤ) :
    let B:=rowBits x
    let cmp:=powerBelow b e (fromNat B x.weight.num.natAbs) (fromNat B x.weight.den)
    (cmp.result=true ↔ (b:ℚ)^e≤x.weight) ∧
      cmp.gates≤5*e.natAbs*b*(1+e.natAbs*b)+
        2*(5*powerWidth b e.natAbs*(B+powerWidth b e.natAbs))+6*(B+powerWidth b e.natAbs) := by
  intro B cmp
  have fits:=row_fits x
  have a:=fromNat_val B x.weight.num.natAbs fits.1
  have d:=fromNat_val B x.weight.den fits.2
  have den : 0<val (fromNat B x.weight.den):=by rw [d];exact x.weight.den_pos
  have c:=power_below b hb e (fromNat B x.weight.num.natAbs) (fromNat B x.weight.den) den
  have num : (x.weight.num.natAbs:ℚ)=(x.weight.num:ℚ):=by
    have eq : (x.weight.num.natAbs:ℤ)=x.weight.num:=Int.natAbs_of_nonneg (Rat.num_pos.mpr x.positive).le
    calc
      _=((x.weight.num.natAbs:ℤ):ℚ):=by simp
      _=_:=congrArg (fun j:ℤ=>(j:ℚ)) eq
  rw [a,d,num,Rat.num_div_den] at c
  exact c

end MatchingPTAS.WeightBlocks
