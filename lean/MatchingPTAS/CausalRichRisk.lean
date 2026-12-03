import MatchingPTAS.SamplingNumberedSlot

/-! Rank and archive overflow are certified jointly on a single call.
The continuation may record the private tape, rejected buffers, and
chronological failure flags as well as the returned matching. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset LoadTransfer SamplingDriver Sampling Acquisition Concentration EndpointSample
open scoped Classical NNReal ENNReal
variable {n m u v : ℕ}

def suffixSafe (input : Input n) (F : Finset (Fin n)) (hard small : ℕ)
    (target : ℚ) (h : Edge n→Bool) :=
  target<optimumWeight (internalEdges (returned hard input h) F) (fun _=>1) ∧
    (rawSelected input h).card<small ∧ (returned hard input h).card<small

theorem rich_hash_bound {Γ : Type*} (cfg : Config n) (N : ℕ) (d : Input n) (pos : ∀i,0≤cfg.size i)
    (F : Finset (Fin n)) (hard small : ℕ) (target : ℚ)
    (next : (Edge n→Bool)→PMF Γ) (E : Set Γ)
    (clean : ∀h∈(coinLaw (arrivalBias cfg N d.training) (visible_rate_valid _ _ _ pos)).support,suffixSafe d F hard small target h→∀y∈(next h).support,y∉E) :
    hashThen cfg N d pos next E≤suffixFailure cfg N d F hard small target := by
  let μ:=coinLaw (arrivalBias cfg N d.training) (visible_rate_valid _ _ _ pos)
  let S:=fun (z : Edge n→Bool)=>if optimumWeight (internalEdges (returned hard d z) F) (fun _=>1)≤target ∨
    small≤(rawSelected d z).card ∨ small≤(returned hard d z).card then (1:ℚ) else 0
  change oneMean μ _≤(Sampling.mean _ S:ℝ)
  rw [←oneMean_coinLaw _ (visible_rate_valid cfg N d pos) S]
  apply sum_le_sum
  intro z _
  change (μ z).toReal*_≤(μ z).toReal*_
  by_cases live : z∈μ.support
  swap
  · rw [(μ.apply_eq_zero_iff z).mpr live];simp
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  by_cases bad : optimumWeight (internalEdges (returned hard d z) F) (fun _=>1)≤target ∨
      small≤(rawSelected d z).card ∨ small≤(returned hard d z).card
  · simp only [S,if_pos bad]
    have h : (next z).toOuterMeasure Set.univ=1 := ((next z).toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)
    have le:=((next z).toOuterMeasure.mono (Set.subset_univ E)).trans_eq h
    simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞)≠⊤) le
  · simp only [S,if_neg bad,Rat.cast_zero]
    have safe : suffixSafe d F hard small target z := by
      unfold suffixSafe
      exact ⟨lt_of_not_ge (fun v=>bad (Or.inl v)),lt_of_not_ge (fun v=>bad (Or.inr (Or.inl v))),
        lt_of_not_ge (fun v=>bad (Or.inr (Or.inr v)))⟩
    have zero : (next z).toOuterMeasure E=0 := ((next z).toOuterMeasure_apply_eq_zero_iff _).mpr
      (Set.disjoint_left.mpr (fun y hy he=>clean z live safe y hy he))
    simp [zero]

theorem rich_design_risk {Γ : Type*} (g : Design) (e : Labels n m u v) (R d : ℕ)
    (G : Finset (Edge n)) (r : ℕ) (γ : ℚ) (p : ℝ≥0) (hp : p≤1) (F : ℝ)
    (rule : (Fin u→Bool)→Fin n→Finset (Edge n)→ℚ) (E : Set Γ) :
    let N:=g.stages n
    let C:=g.archiveFactor (2*F)
    let X:=fun z=>g.test e R d G r z (rule z)
    let z:=fun (a : Fin m→Bool) j=>a (e.code (e.marker j))
    let y:=fun (a : Fin m→Bool) j=>a (e.code (e.candidate j))
    let input:=fun a (t : (X (z a)).Tape N 0)=>(g.data e R d G r (y a) (z a) (rule (z a)) t).input N
    let mask:=fun a=>e.F R d (z a) (rule (z a))
    ∀(pos : ∀a i,0≤(X (z a)).cfg.size i)
      (next : (a : Fin m→Bool)→(X (z a)).Tape N 0→(Edge n→Bool)→PMF Γ),
    (∀a t,∀h∈(coinLaw (arrivalBias (X (z a)).cfg N (input a t).training) (visible_rate_valid _ _ _ (pos a))).support,
      suffixSafe (input a t) (mask a) (C*n+1) (C*r+1) ((benchmark e.J (mask a):ℚ)/33-3*γ*r) h →
      ∀q∈(next a t h).support,q∉E) →
    productMean (fun _ : Fin m=>sampleCoin p hp) (fun a=>(X (z a)).tapeMean N 0 (fun t=>
      hashThen (X (z a)).cfg N (input a t) (pos a) (next a t) E))≤designRisk g e R d G r γ p hp F rule := by
  intro N C X z y input mask pos next clean
  apply product_mono
  intro a
  apply (X (z a)).tape_mono
  intro t
  exact rich_hash_bound _ _ _ _ _ _ _ _ _ _ (clean a t)

end MatchingPTAS.CausalCall
