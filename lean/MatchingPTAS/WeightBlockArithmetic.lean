import MatchingPTAS.WeightLiveBank
import MatchingPTAS.ResourceBankStorage

/-! The weight-block machine computes its class scaling, rounding, and
retirement tests using rational arithmetic. Class exponents are bounded
by the precision of one original numerator and denominator. -/
namespace MatchingPTAS.WeightBlocks
open Resources Finset WeightSparseBank

def rationalScale (b : ℕ) (i j : ℤ) : ℚ := (b:ℚ)^(i+(b:ℤ)*j+1)

def rationalUnits (b : ℕ) (i j : ℤ) (q : ℚ) := max 1 ⌊(b:ℚ)*q/rationalScale b i j⌋₊

def rationalEnabled (n b : ℕ) (m : ℚ) (k : Key b) : Bool :=
  decide (m<(b:ℚ)*n*(rationalScale b k.1 k.2*(b:ℚ)^(b-1)))

theorem cast_rationalScale (b : ℕ) (i j : ℤ) : (rationalScale b i j:ℝ)=scale b i j := by
  simp [rationalScale,scale]

theorem rational_units_eq (b : ℕ) (i j : ℤ) (q : ℚ) : rationalUnits b i j q=units b i j q := by
  unfold rationalUnits units
  rw [← cast_rationalScale]
  congr 1
  rw [← Int.floor_toNat,← Int.floor_toNat]
  congr 1
  exact_mod_cast (Rat.floor_cast (α:=ℝ) ((b:ℚ)*q/rationalScale b i j)).symm

theorem rational_enabled_eq (n b : ℕ) (m : ℚ) (k : Key b) :
    rationalEnabled n b m k=(rules n b).enabled m k := by
  change decide _ = decide ((m:ℝ)<(b:ℝ)*n*(scale b k.1 k.2*(b:ℝ)^(b-1)))
  rw [← cast_rationalScale]
  congr 1
  exact_mod_cast (rfl : (m<(b:ℚ)*n*(rationalScale b k.1 k.2*(b:ℚ)^(b-1))) =
    (m<(b:ℚ)*n*(rationalScale b k.1 k.2*(b:ℚ)^(b-1))))

theorem class_precision (x : Record n) (B b : ℕ) (bound : recordBound B x) (base : 1 < b) :
    -(B:ℤ) ≤ Int.log b x.weight ∧ Int.log b x.weight ≤ (B:ℤ) := by
  let w := x.weight
  let U := (b:ℚ)^B
  have pos : 0<w.num := Rat.num_pos.mpr x.positive
  have dp : 0<(w.den:ℚ) := by exact_mod_cast w.den_pos
  have npos : 1≤(w.num:ℚ) := by exact_mod_cast (show (1:ℤ)≤w.num by omega)
  have dpos : 1≤(w.den:ℚ) := by exact_mod_cast w.den_pos
  have nbound : w.num≤((2:ℤ)^B) := by
    have h : (w.num.natAbs:ℤ)<(2:ℤ)^B := by exact_mod_cast bound.1
    rw [Int.natAbs_of_nonneg pos.le] at h;exact h.le
  have bpow : (2:ℚ)^B≤U := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (show 2 ≤ b by omega)) B
  have nb : (w.num:ℚ)≤U := (by exact_mod_cast nbound : (w.num:ℚ)≤(2:ℚ)^B).trans bpow
  have db : (w.den:ℚ)≤U := (by exact_mod_cast bound.2.le : (w.den:ℚ)≤(2:ℚ)^B).trans bpow
  have up : 0<U := pow_pos (by exact_mod_cast (show 0<b by omega)) _
  have lo : (b:ℚ)^(-(B:ℤ)) ≤ w := by
    rw [zpow_neg,zpow_natCast,← w.num_div_den]
    change U⁻¹ ≤ (w.num:ℚ)/w.den
    rw [inv_eq_one_div,div_le_div_iff₀ up dp]
    simpa only [one_mul] using db.trans (le_mul_of_one_le_left up.le npos)
  have hi : w≤(b:ℚ)^(B:ℤ) := by
    rw [zpow_natCast,← w.num_div_den]
    exact (div_le_iff₀ dp).mpr (nb.trans (le_mul_of_one_le_right up.le dpos))
  have lowLog := Int.log_mono_right (b:=b) (zpow_pos (by exact_mod_cast (show 0<b by omega) : (0:ℚ)<b) _) lo
  have highLog := Int.log_mono_right (b:=b) x.positive hi
  simpa only [Int.log_zpow base] using And.intro lowLog highLog

theorem live_exponent_precision {n b : ℕ} (B : ℕ) (base : 1 < b) (q : List (Record n))
    (bounded : ∀ x∈q,recordBound B x) (k : Key b) (live : k∈(shape (rules n b) q).keys) :
    -((B:ℤ)+b) ≤ (k.1:ℤ)+(b:ℤ)*k.2+1 ∧ (k.1:ℤ)+(b:ℤ)*k.2+1 ≤ B := by
  obtain ⟨_,x,hx,hit⟩ := (live_spec q k).mp live
  have accept := (accepts_spec b k.1 k.2 x.weight).mp ((mem_hits x k).mp hit)
  have limits := WeightClasses.block_bounds base (k.1:ℤ) (Int.log b x.weight) accept.1
  rw [accept.2] at limits
  have ci := class_precision x B b (bounded x hx) base
  rw [mul_add,mul_one] at limits
  omega

end MatchingPTAS.WeightBlocks
