import MatchingPTAS.WeightCompactKeys

/-! An exact weight-class lookup with a number of comparisons linear in the
precision of the current input record. The machine needs no global range. -/
namespace MatchingPTAS.WeightBlocks
open Finset Resources

def rowBits (x : Record n) := max (Nat.log 2 x.weight.num.natAbs) (Nat.log 2 x.weight.den)+1

theorem row_fits (x : Record n) : recordBound (rowBits x) x := by
  constructor
  · apply (Nat.lt_pow_succ_log_self (b:=2) (by decide) x.weight.num.natAbs).trans_le
    exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (le_max_left _ _))
  · apply (Nat.lt_pow_succ_log_self (b:=2) (by decide) x.weight.den).trans_le
    exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (le_max_right _ _))

theorem row_bits_le (B : ℕ) (x : Record n) (bounded : recordBound B x) : rowBits x≤B := by
  have d := x.weight.den_pos
  have p := Rat.num_pos.mpr x.positive
  have pn : 0<x.weight.num.natAbs := by omega
  unfold rowBits
  apply Nat.succ_le_of_lt
  apply max_lt
  · exact (Nat.log_lt_of_lt_pow pn.ne' bounded.1)
  · exact (Nat.log_lt_of_lt_pow d.ne' bounded.2)

def classByComparisons (b : ℕ) (x : Record n) : ℤ :=
  let B := rowBits x
  let levels := (range (2*B)).filter (fun j : ℕ => (b:ℚ)^((j:ℤ)-B+1)≤x.weight)
  (levels.card:ℤ)-B

theorem comparison_class (b : ℕ) (hb : 1<b) (x : Record n) :
    classByComparisons b x=Int.log b x.weight := by
  let B := rowBits x
  let c := Int.log b x.weight
  have limits := class_precision x B b (row_fits x) hb
  change -(B:ℤ)≤c ∧ c≤B at limits
  have grid : (range (2*B)).filter (fun j : ℕ => (b:ℚ)^((j:ℤ)-B+1)≤x.weight)=range (c+B).toNat := by
    ext j
    simp only [mem_filter,mem_range,Int.zpow_le_iff_le_log hb x.positive]
    change (j<2*B ∧ (j:ℤ)-B+1≤c) ↔ j<(c+B).toNat
    omega
  change ((((range (2*B)).filter _).card:ℕ):ℤ)-B=c
  rw [grid,card_range];omega

def routedKeys (b : ℕ) (x : Record n) : Finset (Key b) :=
  let c := classByComparisons b x
  (univ.filter (fun i : Fin b => (c-(i:ℤ))%b≠0)).image (fun i => (i,WeightClasses.block b i c))

theorem routed_keys_eq (hb : 1<b) (x : Record n) : routedKeys b x=hits b x := by
  simp only [routedKeys,comparison_class b hb,hits]

end MatchingPTAS.WeightBlocks
