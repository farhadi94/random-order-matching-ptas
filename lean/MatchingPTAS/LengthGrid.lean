import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Floor.Ring

/-! The prefix-length guesses are fixed before any stream edge arrives. -/
namespace MatchingPTAS.LengthGrid

noncomputable def lengthAt (factor : ℝ) : ℕ → ℕ
  | 0 => 1
  | i+1 => ⌈factor * lengthAt factor i⌉₊

theorem grows (factor : ℝ) (hf : 1 < factor) (i : ℕ) :
    i+1 ≤ lengthAt factor i ∧ lengthAt factor i < lengthAt factor (i+1) := by
  induction i with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    simp only [lengthAt, Nat.cast_one, mul_one]
    exact Nat.lt_ceil.mpr (by exact_mod_cast hf)
  | succ i ih =>
    have h : i+1+1 ≤ lengthAt factor (i+1) := by omega
    refine ⟨h, ?_⟩
    change lengthAt factor (i+1) < ⌈factor * lengthAt factor (i+1)⌉₊
    rw [Nat.lt_ceil]
    have hpos : 0 < (lengthAt factor (i+1) : ℝ) := by exact_mod_cast (by omega : 0 < lengthAt factor (i+1))
    nlinarith [mul_pos (sub_pos.mpr hf) hpos]

theorem geometric (factor : ℝ) (hf : 1 < factor) (i : ℕ) :
    factor^i ≤ (lengthAt factor i : ℝ) := by
  induction i with
  | zero => simp [lengthAt]
  | succ i ih =>
    calc
      _ = factor * factor^i := pow_succ' _ _
      _ ≤ factor * (lengthAt factor i : ℝ) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ ≤ _ := Nat.le_ceil _

/-- A completed copy covers a 1/factor fraction of the actual stream, with the
same deterministic schedule for all possible lengths. -/
theorem completed_prefix (factor : ℝ) (hf : 1 < factor) (m : ℕ) (hm : 0 < m) :
    ∃ i, lengthAt factor i ≤ m ∧ m < lengthAt factor (i+1) ∧
      (m : ℝ) ≤ factor * lengthAt factor i := by
  have hex : ∃ i, m < lengthAt factor i := ⟨m, by have := (grows factor hf m).1; omega⟩
  let j := Nat.find hex
  have hj : m < lengthAt factor j := Nat.find_spec hex
  have h0 : j ≠ 0 := by
    rintro h
    rw [h] at hj
    simp [lengthAt] at hj
    omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hlo : lengthAt factor i ≤ m := Nat.le_of_not_gt (Nat.find_min hex (by change i < j; omega))
  rw [hi] at hj
  exact ⟨i,hlo,hj,(Nat.lt_ceil.mp hj).le⟩

theorem index_bound (factor : ℝ) (hf : 1 < factor) (i cap : ℕ) (hi : lengthAt factor i ≤ cap) :
    (i : ℝ) ≤ Real.log cap / Real.log factor := by
  have hf0 : 0 < factor := by linarith
  have hpow : factor^i ≤ (cap : ℝ) := (geometric factor hf i).trans (by exact_mod_cast hi)
  have hlog := Real.log_le_log (pow_pos hf0 i) hpow
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos hf)).mpr hlog

end MatchingPTAS.LengthGrid
