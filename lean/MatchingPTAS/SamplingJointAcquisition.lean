import MatchingPTAS.SamplingHashCertificate
import MatchingPTAS.SamplingCensorAveraging
import MatchingPTAS.TrainingPrefixUnion
import MatchingPTAS.ReferenceReady

/-! # Acquiring physical edges under the joint reference, training and hash law

The initial reference coins may have arbitrary real bias. Each later training
window uses its actual finite digit distribution. The last, independent hash
is evaluated on the original suffix edge list.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Sampling Concentration EndpointSample ClockHistory Real
open scoped NNReal Classical
variable {n m k u : ℕ}

/-- A reference-time loss and two later clock-loss events may depend on
the same data. Their three marginal bounds still suffice on the same tape. -/
theorem joint_prefix_union (p : ℝ≥0) (hp : p≤1) (X : (Fin u → Bool) → TrainingTest n m) (N : ℕ)
    (initialLoss : (Fin u→Bool)→Prop) [DecidablePred initialLoss]
    (edgeLoss vertexLoss : (z : Fin u→Bool)→(X z).Tape N 0→Prop)
    (b₀ b₁ b₂ : ℝ) (digits : ∀ z i,i<N→0<(X z).digits i)
    (prior : productMean (fun _=>sampleCoin p hp) (fun z=>if initialLoss z then 1 else 0)≤b₀)
    (edge : ∀ z,(X z).tapeMean N 0 (fun t=>if edgeLoss z t then 1 else 0)≤b₁)
    (vertex : ∀ z,(X z).tapeMean N 0 (fun t=>if vertexLoss z t then 1 else 0)≤b₂) :
    productMean (fun _=>sampleCoin p hp) (fun z=>(X z).tapeMean N 0 (fun t=>
      if initialLoss z ∨ edgeLoss z t ∨ vertexLoss z t then 1 else 0))≤b₀+(b₁+b₂) := by
  let μ := fun _ : Fin u=>sampleCoin p hp
  have per (z : Fin u→Bool) : (X z).tapeMean N 0 (fun t=>
      if initialLoss z ∨ edgeLoss z t ∨ vertexLoss z t then 1 else 0)≤
      (if initialLoss z then (1:ℝ) else 0)+(b₁+b₂) := by
    have h := (X z).tape_mono N 0 _ (fun t=>(if initialLoss z then (1:ℝ) else 0)+
      ((if edgeLoss z t then 1 else 0)+(if vertexLoss z t then 1 else 0))) (fun t=>by
        change (if initialLoss z ∨ edgeLoss z t ∨ vertexLoss z t then (1:ℝ) else 0)≤_
        split_ifs <;> grind)
    rw [(X z).tape_add,(X z).tape_add,(X z).tape_const _ _ _ (fun i _ hi=>digits z i (by omega))] at h
    exact h.trans (add_le_add_right (add_le_add (edge z) (vertex z)) _)
  apply (product_mono μ per).trans
  rw [product_add,sample_constant]
  exact add_le_add prior (le_refl _)

/-- The conditional training union and the possibly nonadapted short-prefix
event are paid separately under the same tape. No lower bound on the desired
comparison threshold is needed to exclude a raw overflow. -/
theorem physical_joint_acquisition (p : ℝ≥0) (hp : p≤1) (X : (Fin u → Bool) → TrainingTest n m)
    (N hard small : ℕ) (fits : small≤hard) (hk : 0<k)
    (deviation : ℚ) (hdev : 0≤deviation) (intensity ξ ξprefix : ℝ)
    (d : (z : Fin u→Bool) → (X z).Tape N 0 → Input n)
    (F : (Fin u→Bool) → Finset (Fin n)) (target : (Fin u→Bool) → ℚ)
    (ready : (Fin u→Bool) → Prop) [DecidablePred ready]
    (xs : (Fin u→Bool) → List (Edge n)) (prefixLoss : (z : Fin u→Bool) → (X z).Tape N 0 → Prop)
    (positive : ∀ z i,i<N→0<(X z).digits i) (rate : ∀ z i,0≤(X z).cfg.size i)
    (training : productMean (fun _=>sampleCoin p hp) (fun z=>if ready z then (X z).tapeMean N 0
      (fun t=>if (X z).deviates N 0 ⟨initial n,xs z⟩ t then 1 else 0) else 1)≤ξ)
    (loss : productMean (fun _=>sampleCoin p hp) (fun z=>(X z).tapeMean N 0
      (fun t=>if prefixLoss z t then 1 else 0))≤ξprefix)
    (certify : ∀ z t,ready z→¬(X z).deviates N 0 ⟨initial n,xs z⟩ t→¬prefixLoss z t→
      HashCertificate (X z).cfg N (d z t) (F z) k deviation (target z) intensity) :
    (∀ z t h,returned hard (d z t) h⊆(d z t).suffix.toFinset ∧ (returned hard (d z t) h).card≤hard) ∧
    productMean (fun _=>sampleCoin p hp) (fun z=>(X z).tapeMean N 0 (fun t=>
      suffixFailure (X z).cfg N (d z t) (F z) hard small (target z)))≤
      ξ+ξprefix+(exp (-2*(deviation:ℝ)^2/k)+exp (intensity-small*log 2)) := by
  refine ⟨fun _ _ _=>original_and_bounded _ _ _,?_⟩
  let b := exp (-2*(deviation:ℝ)^2/k)+exp (intensity-small*log 2)
  have nb : 0≤b := by dsimp [b]; positivity
  let initbad (z : Fin u→Bool) (t : (X z).Tape N 0) := if ready z then
    (if (X z).deviates N 0 ⟨initial n,xs z⟩ t then (1:ℝ) else 0) else 1
  let missed (z : Fin u→Bool) (t : (X z).Tape N 0) := if prefixLoss z t then (1:ℝ) else 0
  have init (z : Fin u→Bool) : (X z).tapeMean N 0 (initbad z) =
      (if ready z then (X z).tapeMean N 0 (fun t=>if (X z).deviates N 0 ⟨initial n,xs z⟩ t then 1 else 0) else 1) := by
    by_cases ok : ready z
    · simp [initbad,ok]
    · simp only [initbad,if_neg ok]; exact (X z).tape_const _ _ _ (fun j _ h=>positive z j (by omega))
  have per (z : Fin u→Bool) (t : (X z).Tape N 0) :
      suffixFailure (X z).cfg N (d z t) (F z) hard small (target z)≤(initbad z t+missed z t)+b := by
    have ⟨one,cert⟩ := suffix_bernoulli_bound (X z).cfg N (d z t) (F z) hard small fits (target z) deviation hdev intensity hk (rate z)
    by_cases ok : ready z <;> by_cases bad : (X z).deviates N 0 ⟨initial n,xs z⟩ t <;> by_cases fail : prefixLoss z t <;>
      simp only [initbad,missed,ok,bad,fail,if_true,if_false,add_zero,zero_add] <;>
      first | exact cert (certify z t ok bad fail) | linarith
  let μ := fun _ : Fin u=>sampleCoin p hp
  apply (product_mono μ (fun z=>(X z).tape_mono N 0 _ _ (per z))).trans
  simp_rw [TrainingTest.tape_add]
  simp_rw [fun z=>(X z).tape_const N 0 b (fun j _ h=>positive z j (by omega)),init]
  rw [product_add,product_add,sample_constant]
  exact add_le_add (add_le_add training loss) (le_refl _)

end MatchingPTAS.Acquisition
