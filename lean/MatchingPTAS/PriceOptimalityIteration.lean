import MatchingPTAS.PriceOptimality
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Uniform local approximation of the regularized minimizer in bounded
degree. The iteration count is chosen before the graph or its size. -/
namespace MatchingPTAS.Price
open Finset
variable {n : ℕ}

noncomputable def priceIterates (B : Finset (Edge n)) (w : Edge n → ℝ)
    (W s m k : ℝ) : ℕ → Fin n → ℝ
  | 0 => fun _ => 0
  | t+1 => graphUpdate B w W s m k (priceIterates B w W s m k t)

theorem priceIterates_error (B : Finset (Edge n)) (w : Edge n → ℝ) (W s m k : ℝ)
    (hW : 0 ≤ W) (hs : 0 ≤ s) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (step : ∀ v, s*(m+k*(incidentEdges B v).card) ≤ 1) (t : ℕ) (v : Fin n) :
    |priceIterates B w W s m k t v - bestPrices B w m k W hW v| ≤ (1-s*m)^t*W := by
  let z := bestPrices B w m k W hW
  have hz : InBox W z := (exists_price_minimum B w m k W hW).choose_spec.1
  have hfix := bestPrices_fixed B w m k W s hm hk hs hW
  change |priceIterates B w W s m k t v-z v| ≤ _
  induction t generalizing v with
  | zero => simpa only [priceIterates,zero_sub,abs_neg,abs_of_nonneg (hz v).1,pow_zero,one_mul] using (hz v).2
  | succ t ih =>
    let y := priceIterates B w W s m k t
    have H := update_contraction W s m k ((1-s*m)^t*W) (incidentEdges B v) w (y v) (z v)
      (fun e => y (otherEndpoint v e)) (fun e => z (otherEndpoint v e))
      hs hk (step v) (ih v) (fun e _ => ih (otherEndpoint v e))
    change |graphUpdate B w W s m k y v - graphUpdate B w W s m k z v| ≤ _ at H
    have hf : graphUpdate B w W s m k z v=z v := congrFun hfix v
    rw [hf] at H
    simpa only [priceIterates,pow_succ, y, mul_left_comm,mul_assoc,mul_comm] using H

/-- A single iteration count suffices for every n, edge set and marked
neighborhood with the given degree bound. -/
theorem uniform_price_iterations (degree : ℕ) (W m k τ : ℝ)
    (hW : 0 ≤ W) (hm : 0 < m) (hk : 0 ≤ k) (hτ : 0 < τ) :
    let s := 1/(m+k*degree)
    ∃ t : ℕ, ∀ {n : ℕ} (B : Finset (Edge n)) (w : Edge n → ℝ),
      (∀ v, (incidentEdges B v).card ≤ degree) →
      ∀ v, |priceIterates B w W s m k t v - bestPrices B w m k W hW v| < τ := by
  let s := 1/(m+k*degree)
  have hden : 0 < m+k*degree := by positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hstep : s*(m+k*degree)=1 := by dsimp [s]; field_simp
  have hsm : s*m ≤ 1 := by
    rw [← hstep]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hs.le
  have hcontract : 1-s*m < 1 := by linarith [mul_pos hs hm]
  have hq : 0 ≤ 1-s*m := by linarith
  have hWp : 0 < W+1 := by linarith
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (div_pos hτ hWp) hcontract
  refine ⟨t,?_⟩
  intro n B w hdeg v
  have hlocal (u : Fin n) : s*(m+k*(incidentEdges B u).card) ≤ 1 := by
    rw [← hstep]
    have hd : ((incidentEdges B u).card:ℝ) ≤ degree := by exact_mod_cast hdeg u
    exact mul_le_mul_of_nonneg_left (add_le_add (le_refl m) (mul_le_mul_of_nonneg_left hd hk)) hs.le
  apply (priceIterates_error B w W s m k hW hs.le hm.le hk hlocal t v).trans_lt
  have hp := pow_nonneg hq t
  have hh := (lt_div_iff₀ hWp).1 ht
  nlinarith only [hp,hh]

/-- Equality of weighted rooted neighborhoods to the depth read by the
price algorithm. At each step only the incident edges, their weights,
the center and their opposite endpoints are queried. -/
def agreeToDepth (B C : Finset (Edge n)) (w w' : Edge n → ℝ) : ℕ → Fin n → Prop
  | 0, _ => True
  | t+1, v => incidentEdges B v = incidentEdges C v ∧
      (∀ e ∈ incidentEdges B v, w e=w' e) ∧ agreeToDepth B C w w' t v ∧
      ∀ e ∈ incidentEdges B v, agreeToDepth B C w w' t (otherEndpoint v e)

theorem priceIterates_local (B C : Finset (Edge n)) (w w' : Edge n → ℝ)
    (W s m k : ℝ) (t : ℕ) (v : Fin n) (h : agreeToDepth B C w w' t v) :
    priceIterates B w W s m k t v = priceIterates C w' W s m k t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    obtain ⟨hn,hw,hv,ha⟩ := h
    let x := priceIterates B w W s m k t
    let z := priceIterates C w' W s m k t
    have hc : x v=z v := ih v hv
    have hs : (∑ e ∈ incidentEdges B v, max (w e-x v-x (otherEndpoint v e)) 0) =
        ∑ e ∈ incidentEdges C v, max (w' e-z v-z (otherEndpoint v e)) 0 := by
      rw [← hn]
      exact sum_congr rfl (fun e he => by rw [hw e he,hc,show x (otherEndpoint v e)=
        z (otherEndpoint v e) from ih _ (ha e he)])
    change min W (max (x v-s*(1+m*x v-k*_)) 0)=min W (max (z v-s*(1+m*z v-k*_)) 0)
    rw [hs,hc]

end MatchingPTAS.Price
