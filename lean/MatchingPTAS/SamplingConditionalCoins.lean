import MatchingPTAS.SamplingPrefixLoss
import Mathlib.Data.Fintype.BigOperators

/-! # Conditional count tails at an adaptive stage start

Given a complete clock transcript, each unrevealed coordinate lies in one
remaining interval. Rectangles also allow fixed coordinates or a test that
ignores arbitrary labels. No future count is conditioned on.
-/
noncomputable section
namespace MatchingPTAS.Sampling
open Finset Real
variable {E T : Type*} [Fintype E] [DecidableEq E] [DecidableEq T]

def clockBits (test : E → Finset T) (ω : E → T) : E → Bool := fun e => decide (ω e ∈ test e)

def clockRate (allowed test : E → Finset T) (e : E) : ℚ :=
  ((allowed e ∩ test e).card:ℚ)/(allowed e).card

/-- Conditioning on a rectangular transcript preserves the exact product
Bernoulli law of all subsequent membership tests, for any event of their bits. -/
theorem conditional_coin_law (allowed test : E → Finset T) (h : ∀ e, (allowed e).Nonempty) (f : (E → Bool) → ℚ) :
    (∑ ω ∈ Fintype.piFinset allowed, f (clockBits test ω))/(Fintype.piFinset allowed).card =
      mean (clockRate allowed test) f := by
  classical
  let B (z : E → Bool) (e : E) := if z e then allowed e ∩ test e else allowed e \ test e
  have fiber (z : E → Bool) : (Fintype.piFinset allowed).filter (fun ω => clockBits test ω=z) = Fintype.piFinset (B z) := by
    ext ω; simp only [mem_filter, Fintype.mem_piFinset, funext_iff]
    constructor
    · rintro ⟨ha, hb⟩ e; specialize hb e; cases hz : z e <;> simp_all [B, clockBits]
    · intro ha; constructor
      · intro e; specialize ha e; cases hz : z e <;> simp_all [B]
      · intro e; specialize ha e; cases hz : z e <;> simp_all [B,clockBits]
  have entry (z : E → Bool) (e : E) : ((B z e).card:ℚ)/(allowed e).card = coin (clockRate allowed test e) (z e) := by
    cases hz : z e
    · simp only [B,hz,Bool.false_eq_true,if_false,coin,clockRate]
      have hc := Finset.card_sdiff_add_card_inter (allowed e) (test e)
      have H : ((allowed e \ test e).card:ℚ)+((allowed e ∩ test e).card:ℚ)=(allowed e).card := by exact_mod_cast hc
      have hn : (0:ℚ) < (allowed e).card := by exact_mod_cast (h e).card_pos
      field_simp; linarith
    · simp [B,clockRate,coin,hz]
  have numerator (z : E → Bool) : (∑ ω ∈ Fintype.piFinset allowed, if clockBits test ω=z then f z else 0) =
      ((Fintype.piFinset (B z)).card:ℚ)*f z := by rw [← Finset.sum_filter, fiber, Finset.sum_const, nsmul_eq_mul]
  have atom (z : E → Bool) : ((Fintype.piFinset (B z)).card:ℚ)/(Fintype.piFinset allowed).card =
      ∏ e, coin (clockRate allowed test e) (z e) := by
    rw [Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod,Nat.cast_prod,← Finset.prod_div_distrib]; exact Finset.prod_congr rfl (fun e _ => entry z e)
  have expand (ω : E → T) : f (clockBits test ω) = ∑ z, if clockBits test ω=z then f z else 0 := by simp
  conv_lhs => enter [1,2,ω]; rw [expand]
  rw [Finset.sum_comm]; simp_rw [numerator]; rw [Finset.sum_div]; unfold mean
  apply Finset.sum_congr rfl; intro z _; rw [← atom]; ring

/-- Failure probability for a stage prefix count, conditional on any complete
transcript compatible with the specified clock rectangles. -/
theorem conditional_short_count (allowed test : E → Finset T) (h : ∀ e, (allowed e).Nonempty)
    (A : Finset E) (ignored : ∀ e ∉ A, Disjoint (allowed e) (test e))
    (α : ℝ) (rates : ∀ e ∈ A, ((clockRate allowed test e : ℚ) : ℝ) ≤ 2*α)
    (L : ℕ) (t : ℝ) (budget : 4*α*A.card + t ≤ L) :
    (((∑ ω ∈ Fintype.piFinset allowed, if L ≤ acceptedCount (clockBits test ω) then (1:ℚ) else 0)/(Fintype.piFinset allowed).card : ℚ) : ℝ) ≤ Real.exp (-t/2) := by
  classical
  rw [conditional_coin_law allowed test h (fun z => if L ≤ acceptedCount z then 1 else 0)]
  let p := clockRate allowed test
  have hp (e : E) : 0 ≤ p e ∧ p e ≤ 1 := by
    have hh : (0:ℚ) < (allowed e).card := by exact_mod_cast (h e).card_pos
    refine ⟨div_nonneg (Nat.cast_nonneg _) hh.le, (div_le_one hh).mpr ?_⟩
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_left : allowed e ∩ test e ⊆ allowed e)
  have point (e : E) : ((p e:ℚ):ℝ) ≤ if e ∈ A then 2*α else 0 := by
    by_cases ha : e ∈ A
    · simpa only [if_pos ha] using rates e ha
    · simp [ha,p,clockRate,Finset.disjoint_iff_inter_eq_empty.mp (ignored e ha)]
  have H := Finset.sum_le_sum (s := univ) (fun e _ => point e)
  rw [← Finset.sum_filter] at H; simp only [Finset.filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at H
  apply (archive_overflow p hp L).trans; apply Real.exp_le_exp.mpr
  have hlog : (1:ℝ)/2 ≤ log 2 := by have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2); norm_num at hh ⊢; linarith
  nlinarith [mul_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) (sub_nonneg.mpr hlog)]

end MatchingPTAS.Sampling
