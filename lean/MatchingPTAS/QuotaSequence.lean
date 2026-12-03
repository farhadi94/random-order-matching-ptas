import MatchingPTAS.QuotaSplitLaw

/-! Iteration of the exact window law on a single uniform permutation.
The processing routine can update its state using the entire ordered
prefix, and that state can be used to choose the subsequent window size. -/
noncomputable section
namespace MatchingPTAS.Resources
open Finset PrefixOrders
variable {α σ : Type*} [DecidableEq α]

private theorem order_binomial_swap (p : ℝ) (S : Finset α) (f : ℕ → List α → ℝ) :
    orderMean S (fun q => binomialMean p S.card 0 (fun k => f k q)) =
      binomialMean p S.card 0 (fun k => orderMean S (f k)) := by
  simp_rw [count_marked p S]
  unfold orderMean
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro U _
  rw [← Finset.mul_sum,mul_div_assoc]

def windowRun (process : σ → List α → σ) (finish : σ → List α → ℝ) :
    List (σ → ℝ) → σ → List α → ℝ
  | [],s,q => finish s q
  | rate::ls,s,q => binomialMean (rate s) q.length 0 (fun k =>
      windowRun process finish ls (process s (q.take k)) (q.drop k))

def markedRun (process : σ → List α → σ) (finish : σ → List α → ℝ) :
    List (σ → ℝ) → σ → Finset α → ℝ
  | [],s,S => orderMean S (finish s)
  | rate::ls,s,S => ∑ U∈S.powerset,markMass (rate s) S U *
      orderMean U (fun x => markedRun process finish ls (process s x) (S \ U))

theorem window_run_law (process : σ → List α → σ) (finish : σ → List α → ℝ)
    (rates : List (σ → ℝ)) (s : σ) (S : Finset α) :
    orderMean S (windowRun process finish rates s) = markedRun process finish rates s S := by
  induction rates generalizing s S with
  | nil => rfl
  | cons rate ls ih =>
    let f := fun x y => windowRun process finish ls (process s x) y
    calc
      _ = orderMean S (fun q => binomialMean (rate s) S.card 0 (fun k => f (q.take k) (q.drop k))) := by
        unfold orderMean
        congr 1
        exact Finset.sum_congr rfl (fun q hq => by simp only [windowRun,order_length hq,f])
      _ = binomialMean (rate s) S.card 0 (fun k => orderMean S (fun q => f (q.take k) (q.drop k))) :=
        order_binomial_swap (rate s) S _
      _ = markedOrders (rate s) S f := quota_split_law S (rate s) f
      _ = _ := by
        unfold markedOrders
        change _ = ∑ U∈S.powerset,markMass (rate s) S U * orderMean U _
        simp only [f,ih]

end MatchingPTAS.Resources
