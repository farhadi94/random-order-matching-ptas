import MatchingPTAS.UnknownLengthMachine
import MatchingPTAS.ResourceCopies
import Mathlib.Data.Rat.Floor

/-! Public horizon counts and prefix lengths can be computed with rational
comparisons on a logarithmic grid. -/
namespace MatchingPTAS.UnknownLength
open Finset LengthGrid

def rationalLength (f : ℚ) : ℕ → ℕ
  | 0 => 1
  | j+1 => ⌈f*(rationalLength f j:ℕ)⌉₊

theorem rational_length_eq (f : ℚ) (j : ℕ) : rationalLength f j=lengthAt (f:ℝ) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [rationalLength,lengthAt,←ih]
    rw [← Int.ceil_toNat,← Int.ceil_toNat]
    congr 1
    exact_mod_cast (Rat.ceil_cast (α:=ℝ) (f*(rationalLength f j:ℕ))).symm

/-- For a fixed rational ratio, any integer K with f^K≥2 suffices.
Evaluation uses only the public precision of n. -/
def publicBankSize (n K : ℕ) (f : ℚ) :=
  let m := max 1 (n*n)
  (((range (K*(Nat.log 2 m+1))).filter (fun j => f^j<(m:ℚ))).card)+1

theorem bank_size_bound (n K : ℕ) (f : ℝ) (ratio : 1<f) (double : 2≤f^K) :
    bankSize n f ≤ K*(Nat.log 2 (max 1 (n*n))+1)+1 := by
  let m := max 1 (n*n)
  let l := Nat.log 2 m+1
  have pm : 0<m := by dsimp [m];omega
  have pf : 0<f := by linarith
  have upto : (m:ℝ)≤f^(K*l) := by
    have two : (m:ℝ)≤(2:ℝ)^l := by exact_mod_cast (Nat.lt_pow_succ_log_self (b:=2) (by decide) m).le
    exact two.trans (by rw [pow_mul];exact pow_le_pow_left₀ (by norm_num) double l)
  have bound := Real.log_le_log (by exact_mod_cast pm) upto
  rw [Real.log_pow] at bound
  have cal : Real.log (m:ℝ)/Real.log f≤(K*l:ℕ) := (div_le_iff₀ (Real.log_pos ratio)).mpr bound
  exact Nat.succ_le_succ (Nat.ceil_le.mpr cal)

theorem public_size_eq (n K : ℕ) (f : ℚ) (ratio : 1<f) (double : 2≤f^K) :
    publicBankSize n K f=bankSize n (f:ℝ) := by
  let m := max 1 (n*n)
  let J := K*(Nat.log 2 m+1)
  let x := Real.log (m:ℝ)/Real.log (f:ℝ)
  let t := ⌈x⌉₊
  have posm : 0<(m:ℝ) := by exact_mod_cast (show 0<m by dsimp [m];omega)
  have ratio' : 1<(f:ℝ) := by exact_mod_cast ratio
  have pf : 0<(f:ℝ) := by linarith
  have enough : t≤J := Nat.le_of_succ_le_succ (bank_size_bound n K (f:ℝ) ratio' (by exact_mod_cast double))
  have test (j : ℕ) : f^j<(m:ℚ) ↔ j<t := by
    change _ ↔ j<⌈Real.log (m:ℝ)/Real.log (f:ℝ)⌉₊
    rw [Nat.lt_ceil,lt_div_iff₀ (Real.log_pos ratio'),←Real.log_pow,
      Real.log_lt_log_iff (pow_pos pf _) posm]
    exact_mod_cast (Iff.rfl : f^j<(m:ℚ) ↔ f^j<(m:ℚ))
  have grid : (range J).filter (fun j => f^j<(m:ℚ))=range t := by
    ext j;simp only [mem_filter,mem_range,test];omega
  change ((range J).filter (fun j => f^j<(m:ℚ))).card+1=t+1
  rw [grid,card_range]

end MatchingPTAS.UnknownLength
