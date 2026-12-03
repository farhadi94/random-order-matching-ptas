import MatchingPTAS.SamplingArchive
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Overflow of the suffix archive

The trial probabilities need not be identical. Using the generating function at two
makes the tail depend on their sum, even for an ambient input with quadratically
many physical edges.
-/
noncomputable section
namespace MatchingPTAS.Sampling
open Finset Real
variable {E : Type*} [Fintype E] [DecidableEq E]

def acceptedCount (z : E → Bool) : ℕ := (univ.filter (fun e => z e)).card

theorem count_generating_function (p : E → ℚ) :
    mean p (fun z => (2:ℚ)^(acceptedCount z)) = ∏ e, (1+p e) := by
  have hp (z : E → Bool) : (2:ℚ)^acceptedCount z = ∏ e, if z e then 2 else 1 := by
    rw [← Finset.prod_filter (s := univ) (fun e => (z e : Prop)) (fun _ => (2:ℚ))]; simp [acceptedCount]
  simp_rw [hp]; rw [mean_product p (fun _ b => if b then 2 else 1)]
  apply Finset.prod_congr rfl; intro e _; simp [coin]; ring

/-- Finite-product Chernoff estimate for the number of accepted physical labels. -/
theorem archive_overflow (p : E → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (L : ℕ) :
    ((mean p (fun z => if L ≤ acceptedCount z then 1 else 0) : ℚ) : ℝ) ≤
      exp ((∑ e, (p e:ℝ))-L*log 2) := by
  have point (z : E → Bool) : (2:ℚ)^L*(if L ≤ acceptedCount z then 1 else 0) ≤ (2:ℚ)^(acceptedCount z) := by
    split <;> rename_i h
    · simp only [mul_one]; exact pow_le_pow_right₀ (by norm_num) h
    · simp
  have H := mean_mono p hp point
  rw [mean_scale p ((2:ℚ)^L) (fun z => if L ≤ acceptedCount z then 1 else 0), count_generating_function] at H
  have HH : (2:ℝ)^L*(mean p (fun z => if L ≤ acceptedCount z then 1 else 0):ℚ) ≤ ∏ e, (1+(p e:ℝ)) := by exact_mod_cast H
  have prod : (∏ e, (1+(p e:ℝ))) ≤ ∏ e, exp (p e:ℝ) :=
    Finset.prod_le_prod (fun i _ => by have := (hp i).1; positivity) (fun i _ => by linarith [Real.add_one_le_exp (p i:ℝ)])
  rw [← Real.exp_sum] at prod
  calc
    _ ≤ exp (∑ e, (p e:ℝ))/(2:ℝ)^L := (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using HH.trans prod)
    _ = _ := by rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]

end MatchingPTAS.Sampling
