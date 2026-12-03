import MatchingPTAS.WeightClasses
import Mathlib.Data.Int.Interval

/-! Only logarithmically many nonempty weight bands are live per offset.
The maximum used in the cutoff is the maximum weight seen so far. -/
namespace MatchingPTAS.WeightRetirement
open Finset

/-- A later increase of the observed maximum can only retire more bands.
Consequently every finally live band has received its full subsequence. -/
theorem live_earlier {old new upper c : ℝ} (hmono : old ≤ new)
    (hlive : new < c*upper) : old < c*upper := hmono.trans_lt hlive

/-- All comparator edges in retired blocks together cost at most 1/b
of the observed heaviest edge. -/
theorem discarded_weight {E : Type*} (P : Finset E) (w : E → ℝ)
    (n b : ℕ) (hn : 0 < n) (hb : 0 < b) (max : ℝ) (hm : 0 ≤ max)
    (hcard : P.card ≤ n) (hsmall : ∀ e ∈ P, w e ≤ max / ((b:ℝ)*n)) :
    ∑ e ∈ P, w e ≤ max / b := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hc : (P.card:ℝ) ≤ n := by exact_mod_cast hcard
  calc
    ∑ e ∈ P, w e ≤ ∑ _e ∈ P, max/((b:ℝ)*n) := sum_le_sum hsmall
    _ = (P.card:ℝ)*(max/((b:ℝ)*n)) := by simp
    _ ≤ (n:ℝ)*(max/((b:ℝ)*n)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

/-- The lower class boundaries are b^j. The upper boundary of such a
block is b^(j+b-1). If the lower boundary is ≤M and the upper boundary
is >M/(bn), only b+log_b n+1 distinct integer labels j are possible.
This statement also covers negative class labels and arbitrary M>0. -/
theorem live_start_count {n b : ℕ} (hn : 0 < n) (hb : 1 < b) (M : ℝ)
    (hM : 0 < M) (starts : Finset ℤ)
    (hseen : ∀ j ∈ starts, (b:ℝ)^j ≤ M)
    (hlive : ∀ j ∈ starts, M/((b:ℝ)*n) < (b:ℝ)^j*(b:ℝ)^(b-1)) :
    starts.card ≤ b+Nat.log b n+1 := by
  have hbR : (1:ℝ) < b := by exact_mod_cast hb
  have hb0 : 0 < (b:ℝ) := by linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnupper := Int.lt_zpow_succ_log_self (R:=ℝ) hb (n:ℝ)
  rw [Int.log_natCast] at hnupper
  let t := Int.log b M
  let d : ℤ := (b:ℤ) + Nat.log b n
  have hsub : starts ⊆ Icc (t-d) t := by
    intro j hj
    refine mem_Icc.mpr ⟨?_,(Int.zpow_le_iff_le_log hb hM).1 (hseen j hj)⟩
    have h := (div_lt_iff₀ (mul_pos hb0 hn0)).1 (hlive j hj)
    have hrepr : ((b:ℝ)^j*(b:ℝ)^(b-1))*((b:ℝ)*n) = ((b:ℝ)^j*(b:ℝ)^b)*(n:ℝ) := by
      have hbpow : (b:ℝ)^(b-1)*(b:ℝ) = (b:ℝ)^b := by
        rw [← pow_succ,show b-1+1=b by omega]
      calc
        _ = ((b:ℝ)^j*((b:ℝ)^(b-1)*(b:ℝ)))*(n:ℝ) := by ring
        _ = _ := by rw [hbpow]
    have hp : (b:ℝ)^t < (b:ℝ)^(j+(b:ℤ)+((Nat.log b n:ℕ):ℤ)+1) := by
      calc
        (b:ℝ)^t ≤ M := Int.zpow_log_le_self hb hM
        _ < ((b:ℝ)^j*(b:ℝ)^b)*(n:ℝ) := h.trans_eq hrepr
        _ < ((b:ℝ)^j*(b:ℝ)^b)*((b:ℝ)^(((Nat.log b n:ℕ):ℤ)+1)) :=
          mul_lt_mul_of_pos_left hnupper (mul_pos (zpow_pos hb0 j) (pow_pos hb0 b))
        _ = _ := by
          rw [show j+(b:ℤ)+((Nat.log b n:ℕ):ℤ)+1 =
            (j+(b:ℤ))+(((Nat.log b n:ℕ):ℤ)+1) by omega,
            zpow_add₀ hb0.ne' (j+(b:ℤ)) _, zpow_add₀ hb0.ne' j _, zpow_natCast]
    have hle : t < j+(b:ℤ)+((Nat.log b n:ℕ):ℤ)+1 :=
      (zpow_lt_zpow_iff_right₀ hbR).1 hp
    dsimp only [d]
    omega
  have hcard := card_le_card hsub
  rw [Int.card_Icc] at hcard
  dsimp only [d] at hcard
  omega


/-- The same bound for the actual distinct block numbers at a fixed offset. -/
theorem live_block_count {n b : ℕ} (hn : 0 < n) (hb : 1 < b) (M : ℝ)
    (hM : 0 < M) (offset : ℤ) (blocks : Finset ℤ)
    (hseen : ∀ k ∈ blocks, (b:ℝ)^(offset+(b:ℤ)*k+1) ≤ M)
    (hlive : ∀ k ∈ blocks,
      M/((b:ℝ)*n) < (b:ℝ)^(offset+(b:ℤ)*k+1)*(b:ℝ)^(b-1)) :
    blocks.card ≤ b+Nat.log b n+1 := by
  let start (k : ℤ) := offset+(b:ℤ)*k+1
  have hinj : Function.Injective start := by
    intro a c h
    dsimp [start] at h
    have hmul : (b:ℤ)*a=(b:ℤ)*c := by omega
    exact mul_left_cancel₀ (by exact_mod_cast (show b≠0 by omega)) hmul
  have H := live_start_count hn hb M hM (blocks.image start)
    (fun j hj => by obtain ⟨k,hk,rfl⟩ := mem_image.mp hj; exact hseen k hk)
    (fun j hj => by obtain ⟨k,hk,rfl⟩ := mem_image.mp hj; exact hlive k hk)
  rwa [card_image_of_injective _ hinj] at H

end MatchingPTAS.WeightRetirement
