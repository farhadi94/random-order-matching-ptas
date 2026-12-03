import MatchingPTAS.DisjointSamples
import MatchingPTAS.EndpointSample

/-! Comparison edges lost during the initial reference censor. The matching
may be chosen after the censor has determined eligibility and before the
disjoint candidate marks are exposed. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open Finset Concentration
open scoped Classical NNReal

private theorem constant_coin (p : ℝ≥0) (hp : p≤1) (u : ℕ) (c : ℝ) :
    productMean (fun _ : Fin u => sampleCoin p hp) (fun _ => c)=c := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change oneMean (sampleCoin p hp) (fun _ => productMean (fun _ : Fin u => sampleCoin p hp) (fun _ => c))=c
    rw [show (fun _ : Bool => productMean (fun _ : Fin u => sampleCoin p hp) (fun _ => c))=(fun _ => c) from funext (fun _ => ih)]
    simp [oneMean,sampleCoin,Fintype.sum_bool,PMF.ofFintype_apply,NNReal.coe_sub hp];ring

theorem selected_coin_moment (p : ℝ≥0) (hp : p≤1) (A : Finset (Fin v)) :
    productMean (fun _ => sampleCoin p hp) (fun z => (2:ℝ)^(A.filter (fun i => z i)).card) =
    (1+(p:ℝ))^A.card := by
  let g := fun i (b : Bool) => if i∈A ∧ b=true then (2:ℝ) else 1
  have point (z : Fin v → Bool) : (2:ℝ)^(A.filter (fun i => z i)).card = ∏ i,g i (z i) := by
    have same : (univ : Finset (Fin v)).filter (fun i => i∈A ∧ z i=true)=A.filter (fun i => z i) := by ext;simp
    rw [show (∏ i,g i (z i))=∏ _i∈univ.filter (fun i => i∈A ∧ z i=true),(2:ℝ) by
      rw [Finset.prod_filter],same];simp
  simp_rw [point,product_test]
  have one (i : Fin v) : oneMean (sampleCoin p hp) (g i) = if i∈A then 1+(p:ℝ) else 1 := by
    by_cases h : i∈A <;> simp [g,h,oneMean,sampleCoin,Fintype.sum_bool,PMF.ofFintype_apply,NNReal.coe_sub hp] <;> ring
  simp_rw [one,← Finset.prod_filter]
  simp

theorem fixed_censor_loss (p : ℝ≥0) (hp : p≤1) (A : Finset (Fin v)) (L : ℕ) (slack : ℝ)
    (gate : 2*A.card*(p:ℝ)+slack≤L) :
    productMean (fun _ => sampleCoin p hp) (fun z => if L≤(A.filter (fun i => z i)).card then 1 else 0)
      ≤ Real.exp (-slack/2) := by
  let μ := fun _ : Fin v => sampleCoin p hp
  have mark := product_mono μ (f:=fun z => (2:ℝ)^L*(if L≤(A.filter (fun i => z i)).card then 1 else 0))
    (g:=fun z => (2:ℝ)^(A.filter (fun i => z i)).card) (fun z => by
      split_ifs with h; · simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h
      · simp)
  rw [product_scale,selected_coin_moment] at mark
  have moment : (1+(p:ℝ))^A.card ≤ Real.exp (A.card*(p:ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (p:ℝ)]) _
  have log2 : (1:ℝ)/2≤Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2);norm_num at h ⊢;linarith
  calc
    _ ≤ Real.exp (A.card*(p:ℝ))/(2:ℝ)^L := (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using mark.trans moment)
    _ = Real.exp (A.card*(p:ℝ)-L*Real.log 2) := by
      rw [Real.exp_sub,Real.exp_nat_mul (Real.log 2) L,Real.exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [gate,mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) L)])

theorem adaptive_censor_loss (p : ℝ≥0) (hp : p≤1) (ref : Fin u ↪ Fin m) (cand : Fin v ↪ Fin m)
    (separate : ∀ i j,ref i≠cand j) (select : (Fin u → Bool) → Finset (Fin v)) (r : ℝ)
    (size : ∀ z,((select z).card:ℝ)≤r) (L : ℕ) (slack : ℝ) (gate : 2*r*(p:ℝ)+slack≤L) :
    productMean (fun _ => sampleCoin p hp) (fun w =>
      if L≤((select (fun i => w (ref i))).filter (fun j => w (cand j))).card then 1 else 0) ≤ Real.exp (-slack/2) := by
  let f := fun (z : Fin u → Bool) (y : Fin v → Bool) => if L≤((select z).filter (fun j => y j)).card then (1:ℝ) else 0
  change productMean (fun _ => sampleCoin p hp) (fun w => f (fun i => w (ref i)) (fun j => w (cand j))) ≤ _
  rw [disjoint_samples (fun _ => sampleCoin p hp) ref cand separate f]
  apply (product_mono _ (g:=fun _ => Real.exp (-slack/2)) ?_).trans_eq (constant_coin p hp u _)
  intro z
  exact fixed_censor_loss p hp (select z) L slack (by
    nlinarith only [gate,mul_le_mul_of_nonneg_right (size z) p.coe_nonneg])

end MatchingPTAS.EndpointSample
