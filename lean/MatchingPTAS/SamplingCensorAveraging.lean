import MatchingPTAS.CensorPrefixLoss

/-! # Averaging a conditional acquisition over all initial physical labels

The candidate and marker coordinates are disjoint parts of a single initial
sample of original labels. The conditional rank/size theorem may be applied
at every fixed candidate sample. Only a comparison selected from the marker
sample enters the extra initial loss.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset Concentration EndpointSample Real
open scoped NNReal Classical

theorem sample_constant (p : ℝ≥0) (hp : p≤1) (u : ℕ) (c : ℝ) :
    productMean (fun _ : Fin u => sampleCoin p hp) (fun _=>c)=c := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change oneMean (sampleCoin p hp) (fun _=>productMean (fun _ : Fin u=>sampleCoin p hp) (fun _=>c))=c
    rw [show (fun _ : Bool=>productMean (fun _ : Fin u=>sampleCoin p hp) (fun _=>c))=(fun _=>c) from funext (fun _=>ih)]
    simp [oneMean,sampleCoin,Fintype.sum_bool,PMF.ofFintype_apply,NNReal.coe_sub hp];ring

theorem average_censor_call (p : ℝ≥0) (hp : p≤1) (ref : Fin u↪Fin m) (cand : Fin v↪Fin m)
    (sep : ∀ i j,ref i≠cand j) (prob loss : (Fin v→Bool)→(Fin u→Bool)→ℝ) (base ξ : ℝ)
    (conditional : ∀ x,productMean (fun _=>sampleCoin p hp) (prob x)≤base+productMean (fun _=>sampleCoin p hp) (loss x))
    (early : productMean (fun _=>sampleCoin p hp) (fun w=>loss (fun j=>w (cand j)) (fun i=>w (ref i)))≤ξ) :
    productMean (fun _=>sampleCoin p hp) (fun w=>prob (fun j=>w (cand j)) (fun i=>w (ref i)))≤base+ξ := by
  have dis : ∀ j i,cand j≠ref i := fun j i=>(sep i j).symm
  let μ := fun _ : Fin m=>sampleCoin p hp
  rw [disjoint_samples μ cand ref dis prob]
  rw [disjoint_samples μ cand ref dis loss] at early
  apply (product_mono _ conditional).trans
  rw [product_add,sample_constant]
  exact add_le_add_right early _

/-- Adds the actual censor-loss tail to the conditional acquisition failure.
There need not be a uniform upper bound on censor loss for an individual
candidate sample. -/
theorem physical_censor_bound (p : ℝ≥0) (hp : p≤1) (ref : Fin u↪Fin m) (cand : Fin v↪Fin m)
    (sep : ∀ i j,ref i≠cand j) (prob : (Fin v→Bool)→(Fin u→Bool)→ℝ)
    (Q : (Fin u→Bool)→Finset (Fin v)) (L : ℕ) (r slack base : ℝ)
    (count : ∀ z,((Q z).card:ℝ)≤r) (gate : 2*r*(p:ℝ)+slack≤L)
    (conditional : ∀ x, productMean (fun _=>sampleCoin p hp) (prob x)≤base+
      productMean (fun _=>sampleCoin p hp) (fun z=>if L≤((Q z).filter (fun j=>x j)).card then 1 else 0)) :
    productMean (fun _=>sampleCoin p hp) (fun w=>prob (fun j=>w (cand j)) (fun i=>w (ref i)))≤base+exp (-slack/2) :=
  average_censor_call p hp ref cand sep prob (fun x z=>if L≤((Q z).filter (fun j=>x j)).card then 1 else 0)
    base _ conditional (adaptive_censor_loss p hp ref cand sep Q r count L slack gate)

end MatchingPTAS.Acquisition
