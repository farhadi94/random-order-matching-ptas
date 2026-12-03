import MatchingPTAS.SamplingJointAcquisition

/-! # A joint acquisition call on one global initial labeling

Only original labels are returned. Every failure event in this theorem has
its own physical clock or hash interpretation. -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset SamplingDriver Sampling Concentration EndpointSample Real
open scoped NNReal Classical
variable {n m u v h k : ℕ}

theorem jointly_labeled_call (p : ℝ≥0) (hp : p≤1) (ref : Fin u↪Fin h) (cand : Fin v↪Fin h)
    (disjoint : ∀ i j,ref i≠cand j) (X : (Fin u→Bool)→TrainingTest n m) (N hard small : ℕ) (fits : small≤hard)
    (hk : 0<k) (deviation : ℚ) (hdev : 0≤deviation) (intensity ξ bEdge bVertex : ℝ)
    (d : (Fin v→Bool)→(z : Fin u→Bool)→(X z).Tape N 0→Input n)
    (F : (Fin u→Bool)→Finset (Fin n)) (target : (Fin u→Bool)→ℚ)
    (ready : (Fin u→Bool)→Prop) [DecidablePred ready] (xs : (Fin v→Bool)→(Fin u→Bool)→List (Edge n))
    (edgeLoss vertexLoss : (Fin v→Bool)→(z : Fin u→Bool)→(X z).Tape N 0→Prop)
    (Q : (Fin u→Bool)→Finset (Fin v)) (L : ℕ) (r slack : ℝ)
    (count : ∀ z,((Q z).card:ℝ)≤r) (gate : 2*r*(p:ℝ)+slack≤L)
    (digits : ∀ z i,i<N→0<(X z).digits i) (rate : ∀ z i,0≤(X z).cfg.size i)
    (training : ∀ y,productMean (fun _=>sampleCoin p hp) (fun z=>if ready z then (X z).tapeMean N 0
      (fun t=>if (X z).deviates N 0 ⟨initial n,xs y z⟩ t then 1 else 0) else 1)≤ξ)
    (edge : ∀ y z,(X z).tapeMean N 0 (fun t=>if edgeLoss y z t then 1 else 0)≤bEdge)
    (vertex : ∀ y z,(X z).tapeMean N 0 (fun t=>if vertexLoss y z t then 1 else 0)≤bVertex)
    (certify : ∀ y z t,ready z→¬(X z).deviates N 0 ⟨initial n,xs y z⟩ t→
      ( ((Q z).filter (fun j=>y j)).card<L ) → ¬edgeLoss y z t→¬vertexLoss y z t→
      HashCertificate (X z).cfg N (d y z t) (F z) k deviation (target z) intensity) :
    (∀ y z t coins,returned hard (d y z t) coins⊆(d y z t).suffix.toFinset ∧ (returned hard (d y z t) coins).card≤hard) ∧
    productMean (fun _ : Fin h=>sampleCoin p hp) (fun w=>
      let y := fun j=>w (cand j)
      let z := fun i=>w (ref i)
      (X z).tapeMean N 0 (fun t=>suffixFailure (X z).cfg N (d y z t) (F z) hard small (target z)))≤
      (ξ+bEdge+bVertex+(exp (-2*(deviation:ℝ)^2/k)+exp (intensity-small*log 2)))+exp (-slack/2) := by
  refine ⟨fun _ _ _ _=>original_and_bounded _ _ _,?_⟩
  let μ := fun _ : Fin u=>sampleCoin p hp
  let err (y : Fin v→Bool) := productMean μ (fun z=>if L≤((Q z).filter (fun j=>y j)).card then 1 else 0)
  let b := exp (-2*(deviation:ℝ)^2/k)+exp (intensity-small*log 2)
  apply physical_censor_bound p hp ref cand disjoint (fun y z=>(X z).tapeMean N 0 (fun t=>
    suffixFailure (X z).cfg N (d y z t) (F z) hard small (target z))) Q L r slack (ξ+bEdge+bVertex+b) count gate
  intro y
  let early (z : Fin u→Bool) := L≤((Q z).filter (fun j=>y j)).card
  let fail (z : Fin u→Bool) (t : (X z).Tape N 0) := early z ∨ edgeLoss y z t ∨ vertexLoss y z t
  have lost := joint_prefix_union p hp X N early (edgeLoss y) (vertexLoss y) (err y) bEdge bVertex digits
    (le_refl _) (edge y) (vertex y)
  have lost' : productMean (fun _=>sampleCoin p hp) (fun z=>(X z).tapeMean N 0
      (fun t=>@ite ℝ (fail z t) (Classical.propDecidable _) 1 0)) ≤ err y+(bEdge+bVertex) := by
    apply le_trans _ lost
    apply product_mono;intro z;apply (X z).tape_mono;intro t
    by_cases h : fail z t
    · have good : early z ∨ edgeLoss y z t ∨ vertexLoss y z t := h
      simp only [if_pos h,if_pos good,le_refl]
    · have good : ¬(early z ∨ edgeLoss y z t ∨ vertexLoss y z t) := h
      simp only [if_neg h,if_neg good,le_refl]
  have h := (physical_joint_acquisition p hp X N hard small fits hk deviation hdev intensity ξ (err y+(bEdge+bVertex))
    (d y) F target ready (xs y) fail digits rate (training y) lost'
    (fun z t hz ht no=>certify y z t hz ht (lt_of_not_ge (fun h=>no (Or.inl h)))
      (fun h=>no (Or.inr (Or.inl h))) (fun h=>no (Or.inr (Or.inr h))))).2
  exact h.trans_eq (by change ξ+(err y+(bEdge+bVertex))+b=(ξ+bEdge+bVertex+b)+err y;ring)

end MatchingPTAS.Acquisition
