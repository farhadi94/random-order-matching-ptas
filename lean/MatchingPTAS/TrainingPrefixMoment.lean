import MatchingPTAS.TrainingDigits
import MatchingPTAS.SamplingConditionalCoins

/-! Count eligible original records encountered before the sampler freezes.
The exponential moment for one set of digit values can be multiplied over
future windows, even when the eligible edge set was chosen from the past. -/
noncomputable section
namespace MatchingPTAS.ClockHistory
open Finset Sampling
variable {m t : ℕ}

def digitCount (A : Finset (Fin m)) (K : Finset (Fin t)) (w : Fin m → Fin t) :=
  (A.filter (fun e => w e∈K)).card

theorem digit_moment (pos : 0<t) (A : Finset (Fin m)) (K : Finset (Fin t)) :
    digitMean m t (fun w => (2:ℝ)^digitCount A K w)=(1+(K.card:ℝ)/t)^A.card := by
  classical
  let test := fun e : Fin m => if e∈A then K else ∅
  let U := fun _ : Fin m => (univ : Finset (Fin t))
  have count (w : Fin m → Fin t) : acceptedCount (clockBits test w)=digitCount A K w := by
    unfold acceptedCount digitCount
    congr 1
    ext e
    by_cases h : e∈A <;> simp [test,clockBits,h]
  have rate (e : Fin m) : clockRate U test e = if e∈A then (K.card:ℚ)/t else 0 := by
    by_cases h : e∈A <;> simp [clockRate,U,test,h]
  have law := conditional_coin_law U test (fun _ => digits_nonempty pos) (fun z => (2:ℚ)^acceptedCount z)
  rw [count_generating_function] at law
  simp_rw [count,rate] at law
  have fac (e : Fin m) : (1:ℚ)+(if e∈A then (K.card:ℚ)/t else 0) =
      (if e∈A then 1+(K.card:ℚ)/t else 1) := by split <;> simp_all
  simp_rw [fac] at law
  rw [← Finset.prod_filter] at law
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const] at law
  have castLaw := congrArg (fun a : ℚ => (a:ℝ)) law
  push_cast at castLaw
  exact castLaw

theorem digit_smul (c : ℝ) (f : (Fin m → Fin t) → ℝ) :
    digitMean m t (fun w => c*f w)=c*digitMean m t f := by
  simp only [digitMean,← Finset.mul_sum,mul_div_assoc]

theorem moment_bound (pos : 0<t) (A : Finset (Fin m)) (K : Finset (Fin t)) :
    digitMean m t (fun w => (2:ℝ)^digitCount A K w) ≤ Real.exp (A.card*((K.card:ℝ)/t)) := by
  rw [digit_moment pos,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [Real.add_one_le_exp ((K.card:ℝ)/t)]

end MatchingPTAS.ClockHistory
