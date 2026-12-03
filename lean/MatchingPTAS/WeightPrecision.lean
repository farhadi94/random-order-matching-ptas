import MatchingPTAS.Model
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact integer accumulators for adding and comparing matching weights. The
denominator need not be reduced to obtain the linear-in-numerator-precision space bound. -/
namespace MatchingPTAS.WeightPrecision

structure Fraction where
  num : ℕ
  den : ℕ
  positiveDen : 0 < den

def Fraction.val (q : Fraction) : ℚ := q.num / (q.den : ℚ)

def plus (q r : Fraction) : Fraction :=
  ⟨q.num*r.den+r.num*q.den, q.den*r.den, Nat.mul_pos q.positiveDen r.positiveDen⟩

def total : List Fraction → Fraction
  | [] => ⟨0,1,by decide⟩
  | x::xs => plus x (total xs)

theorem plus_val (q r : Fraction) : (plus q r).val = q.val + r.val := by
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.positiveDen.ne'
  have hr : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.positiveDen.ne'
  simp only [Fraction.val, plus, Nat.cast_add, Nat.cast_mul]
  field_simp

theorem total_val (xs : List Fraction) : (total xs).val = (xs.map Fraction.val).sum := by
  induction xs with
  | nil => simp [total,Fraction.val]
  | cons q xs ih => simp [total,plus_val,ih]

theorem accum_bounds (xs : List Fraction) (U : ℕ)
    (h : ∀ q ∈ xs, q.num ≤ U ∧ q.den ≤ U) :
    (total xs).den ≤ U^xs.length ∧ (total xs).num ≤ xs.length*U^xs.length := by
  induction xs with
  | nil => simp [total]
  | cons q xs ih =>
    obtain ⟨hd,hn⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨hqn,hqd⟩ := h q (List.mem_cons_self)
    simp only [total, plus, List.length_cons, pow_succ]
    constructor
    · calc
        _ ≤ U*U^xs.length := Nat.mul_le_mul hqd hd
        _ = _ := Nat.mul_comm _ _
    · calc
        _ ≤ U*U^xs.length + (xs.length*U^xs.length)*U := Nat.add_le_add (Nat.mul_le_mul hqn hd)
          (Nat.mul_le_mul hn hqd)
        _ = _ := by ring

/-- An unreduced numerator and denominator both fit in B·l + log₂(l) + 1 bits,
where l is the number of summands and each input integer fits in B bits. -/
theorem total_fits (xs : List Fraction) (B : ℕ)
    (h : ∀ q ∈ xs, q.num < 2^B ∧ q.den < 2^B) :
    let width := B*xs.length + (Nat.log 2 xs.length + 1)
    (total xs).num < 2^width ∧ (total xs).den < 2^width := by
  dsimp
  have ⟨hd,hn⟩ := accum_bounds xs (2^B) (fun q hq => ⟨(h q hq).1.le,(h q hq).2.le⟩)
  have hlen := Nat.lt_pow_succ_log_self (b:=2) (by decide) xs.length
  rw [pow_add, pow_mul]
  have pos : 0 < (2^B)^xs.length := Nat.pow_pos (Nat.pow_pos (by decide))
  constructor
  · exact hn.trans_lt (by rw [Nat.mul_comm xs.length]; exact Nat.mul_lt_mul_of_pos_left hlen pos)
  · apply hd.trans_lt
    nth_rewrite 1 [← Nat.mul_one ((2^B)^xs.length)]
    apply Nat.mul_lt_mul_of_pos_left _ pos
    exact Nat.one_lt_two_pow (by omega)

end MatchingPTAS.WeightPrecision
