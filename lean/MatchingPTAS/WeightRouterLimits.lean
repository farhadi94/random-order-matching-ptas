import MatchingPTAS.WeightRoutingArithmetic

/-! Bit-width bounds for the addresses processed on an actual update.
They hold for old keys even if this input retires them, and for new keys
even if this input never creates a bounded-range copy for that key. -/
namespace MatchingPTAS.WeightBlocks
open Finset Resources WeightSparseBank
variable {n b : ℕ}

theorem hit_exponent {B : ℕ} (hb : 1<b) (x : Record n) (encoded:recordBound B x) (k : Key b) (hit:k∈hits b x) :
    -((B:ℤ)+b)≤exponent k ∧ exponent k≤B := by
  obtain ⟨yes,eq⟩:=(accepts_spec b k.1 k.2 x.weight).mp ((mem_hits x k).mp hit)
  have bounds:=WeightClasses.block_bounds hb (k.1:ℤ) (Int.log b x.weight) yes
  rw [eq,mul_add,mul_one] at bounds
  have cl:=class_precision x B b encoded hb
  unfold exponent
  omega

theorem block_number_size {B : ℕ} (hb : 1<b) (k : Key b) (lo : -((B:ℤ)+b)≤exponent k) (hi : exponent k≤B) :
    k.2.natAbs≤B+2*b+1 := by
  have base:(1:ℤ)≤b:=by exact_mod_cast (by omega : 1≤b)
  have oi : (k.1:ℤ)<b:=by exact_mod_cast k.1.isLt
  unfold exponent at lo hi
  by_cases pos:0≤k.2
  · have mul : k.2≤(b:ℤ)*k.2:=by simpa using mul_le_mul_of_nonneg_right base pos
    omega
  · have mul : (b:ℤ)*k.2≤k.2:=by simpa using mul_le_mul_of_nonpos_right base (le_of_not_ge pos)
    omega

theorem update_exponents {B : ℕ} (hb : 1<b) (q : List (Record n)) (bounded:∀x∈q,recordBound B x)
    (x : Record n) (fit : recordBound B x) (k : Key b) (present:k∈(shape (rules n b) q).keys∪hits b x) :
    (exponent k).natAbs≤B+b ∧ (exponent k+b).natAbs≤B+b ∧ k.2.natAbs≤B+2*b+1 := by
  have span : -((B:ℤ)+b)≤exponent k ∧ exponent k≤B:=by
    rcases mem_union.mp present with old|new
    · exact live_exponent_precision B hb q bounded k old
    · exact hit_exponent hb x fit k new
  exact ⟨by omega,by omega,block_number_size hb k span.1 span.2⟩

end MatchingPTAS.WeightBlocks
