import MatchingPTAS.WeightSerialRetire

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial
variable {n : ℕ}

/-- Choose between the current prefix maximum and the newly arrived weight.
Both are already stored as reduced rationals, so the Boolean comparison
suffices to select one of the two existing records. -/
def maximumTest (m : ℚ) (x : Record n) :=
  let B:=magnitudeBits m
  let A:=rowBits x
  let left:=multiply (fromNat B m.num.natAbs) (fromNat A x.weight.den)
  let right:=multiply (fromNat B m.den) (fromNat A x.weight.num.natAbs)
  let eq:=difference left.result right.result
  (⟨eq.result.2,left.gates+right.gates+eq.gates⟩ : WithGates Bool)

def maximumGates (B A : ℕ) := 2*(A*(10*(B+A)))+6*(B+A)

theorem maximum_test (m : ℚ) (x : Record n) (nonneg : 0≤m) :
    let y:=maximumTest m x
    (y.result=true ↔ x.weight≤m) ∧ y.gates≤maximumGates (magnitudeBits m) (rowBits x) := by
  intro y
  let A:=rowBits x
  let B:=magnitudeBits m
  let a:=fromNat B m.num.natAbs
  let d:=fromNat B m.den
  let c:=fromNat A x.weight.num.natAbs
  let f:=fromNat A x.weight.den
  let L:=multiply a f
  let R:=multiply d c
  have aa : val a=m.num.natAbs:=fromNat_val _ _ (fits_fraction m).1
  have dd : val d=m.den:=fromNat_val _ _ (fits_fraction m).2
  have cc : val c=x.weight.num.natAbs:=fromNat_val _ _ (row_fits x).1
  have ff : val f=x.weight.den:=fromNat_val _ _ (row_fits x).2
  have lc:=long_product a f
  have rc:=long_product d c
  have sub:=difference_spec L.result R.result
  constructor
  · change (difference L.result R.result).result.2=true ↔ _
    rw [sub.1,show val L.result=_ from lc.1,show val R.result=_ from rc.1,aa,dd,cc,ff]
    have mvc:=nonnegative_ratio m nonneg
    have xvc:=nonnegative_ratio x.weight x.positive.le
    have eq : ((x.weight.num.natAbs:ℚ)/x.weight.den≤(m.num.natAbs:ℚ)/m.den) ↔ x.weight≤m:=by rw [mvc,xvc]
    rw [←eq,div_le_div_iff₀ (by exact_mod_cast x.weight.den_pos) (by exact_mod_cast m.den_pos),Nat.mul_comm m.den]
    norm_cast
  · change L.gates+R.gates+(difference L.result R.result).gates≤_
    have left : L.gates≤A*(10*(B+A)):=lc.2
    have right : R.gates≤A*(10*(B+A)):=rc.2
    rw [sub.2.2]
    change _≤2*(A*(10*(B+A)))+6*(B+A)
    omega

def serialMaximum (m : ℚ) (x : Record n) :=
  let z:=maximumTest m x
  (⟨if z.result then m else x.weight,z.gates⟩ : WithGates ℚ)

theorem serial_maximum (m : ℚ) (x : Record n) (nonneg : 0≤m) :
    (serialMaximum m x).result=max m x.weight ∧ (serialMaximum m x).gates≤maximumGates (magnitudeBits m) (rowBits x) := by
  have ok:=maximum_test m x nonneg
  refine ⟨?_,ok.2⟩
  dsimp only [serialMaximum]
  by_cases earlier:x.weight≤m
  · rw [if_pos (ok.1.mpr earlier),max_eq_left earlier]
  · rw [if_neg (fun h=>earlier (ok.1.mp h)),max_eq_right (le_of_not_ge earlier)]

end MatchingPTAS.WeightBlocks
