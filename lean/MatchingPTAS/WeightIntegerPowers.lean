import MatchingPTAS.WeightRoutingArithmetic
import MatchingPTAS.WeightPrecision

/-! Integer numerator and denominator used in power comparisons and in
rounding an arriving rational weight. -/
namespace MatchingPTAS.WeightBlocks
open WeightPrecision Resources

def powerPair (b : ℕ) (hb : 0<b) (e : ℤ) : Fraction :=
  if 0≤e then ⟨b^e.toNat,1,by decide⟩ else ⟨1,b^(-e).toNat,Nat.pow_pos hb⟩

theorem powerPair_value (b : ℕ) (hb : 0<b) (e : ℤ) : (powerPair b hb e).val=(b:ℚ)^e := by
  unfold powerPair Fraction.val
  split_ifs with pos
  · simp [←zpow_natCast,Int.toNat_of_nonneg pos]
  · have neg : 0≤-e := by omega
    simp [one_div,←zpow_natCast,Int.toNat_of_nonneg neg]

theorem powerPair_fits (b : ℕ) (hb : 0<b) (e : ℤ) (U : ℕ) (lo : -(U:ℤ)≤e) (hi : e≤U) :
    let P := powerPair b hb e
    Fits (b*U+1) P.num ∧ Fits (b*U+1) P.den := by
  have bound (j : ℕ) (h : j≤U) : Fits (b*U+1) (b^j) := by
    unfold Fits
    calc
      b^j ≤ (2^b)^j := Nat.pow_le_pow_left b.lt_two_pow_self.le _
      _ ≤ (2^b)^U := Nat.pow_le_pow_right (by positivity) h
      _ = 2^(b*U) := (pow_mul ..).symm
      _ < 2^(b*U+1) := by
        rw [pow_succ]
        have pos : 0<(2:ℕ)^(b*U) := by positivity
        omega
  have one : Fits (b*U+1) 1 := Nat.one_lt_two_pow (by omega)
  dsimp only [powerPair];split_ifs
  · exact ⟨bound _ (by omega),one⟩
  · exact ⟨one,bound _ (by omega)⟩

def roundRow (b : ℕ) (hb : 0<b) (k : Key b) (x : Record n) :=
  let P := powerPair b hb (exponent k)
  max 1 ((b*x.weight.num.natAbs*P.den)/(x.weight.den*P.num))

theorem roundRow_correct (b : ℕ) (hb : 0<b) (k : Key b) (x : Record n) :
    roundRow b hb k x=units b k.1 k.2 x.weight := by
  let P := powerPair b hb (exponent k)
  have val : P.val=rationalScale b k.1 k.2 := powerPair_value b hb (exponent k)
  have pnum : 0<(P.num:ℚ) := by
    have pos : 0<P.num := by dsimp [P,powerPair];split <;> positivity
    exact_mod_cast pos
  have pden : 0<(P.den:ℚ) := by exact_mod_cast P.positiveDen
  have qden : 0<(x.weight.den:ℚ) := by exact_mod_cast x.weight.den_pos
  have value : ((b*x.weight.num.natAbs*P.den:ℕ):ℚ)/(x.weight.den*P.num) =
      (b:ℚ)*x.weight/rationalScale b k.1 k.2 := by
    have natnum : (x.weight.num.natAbs:ℤ)=x.weight.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr x.positive).le
    have qnum : (x.weight.num.natAbs:ℚ)=x.weight.num := calc
      _ = ((x.weight.num.natAbs:ℤ):ℚ) := by simp
      _ = _ := congrArg (fun j : ℤ => (j:ℚ)) natnum
    calc
      _ = (b:ℚ)*((x.weight.num:ℚ)/x.weight.den)/P.val := by
        push_cast
        rw [qnum];unfold Fraction.val
        field_simp <;> ring
      _ = _ := by rw [Rat.num_div_den,val]
  rw [←rational_units_eq]
  change max 1 _=max 1 ⌊_⌋₊
  congr 1
  rw [←value,←Nat.cast_mul]
  exact (Rat.natFloor_natCast_div_natCast _ _).symm

end MatchingPTAS.WeightBlocks
