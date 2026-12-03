import MatchingPTAS.PatternCharge
import MatchingPTAS.CensorMoments

/-! Transfer a local error bound to a tail estimate on the original independent
endpoint marks. Each active root is charged to a surviving vertex where the
original degree is largest in its ball. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open Finset LocalPatterns Concentration
open scoped NNReal
variable {n m : ℕ}

theorem incident_remaining_bound (e : Fin m → Edge n) (z : Fin m → Bool) (v : Fin n) :
    (incident (remaining e z) v).card ≤ (incidentLabels e v).card := by
  classical
  refine (Finset.card_le_card (t:=(incidentLabels e v).image e) ?_).trans Finset.card_image_le
  intro f hf
  obtain ⟨h, hv⟩ := Finset.mem_filter.mp hf
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_univ _,hv⟩)

/-- A local bound is needed only on nonisolated original vertices surviving
the sample. The explicit concentration truncation K concerns original degrees. -/
theorem rooted_quantity_tail (e : Fin m → Edge n) (p : ℝ≥0) (hp : p ≤ 1) (r K : ℕ)
    (cost : ℕ → ℝ) (quantity : (Fin m → Bool) → Fin n → ℝ) (C W t : ℝ)
    (hm : 0<m) (hw : 0<W) (ht : 0≤t) (hc : 0≤C) (nonneg : ∀ k, 0 ≤ cost k)
    (zero : ∀ z v, v ∉ active e z → quantity z v = 0)
    (localBound : ∀ z v, v ∈ active e z → ∀ k,
      (∀ u ∈ ball (remaining e z) v r, (incidentLabels e u).card ≤ k) →
      (ball (remaining e z) v r).card ≤ (1+2*k)^r → quantity z v ≤ cost k)
    (cap : ∀ k ≤ K, 0<k → (1+2*(k:ℝ))^r*cost k ≤ W)
    (supremum : ∀ k : ℕ, 0<k → (1+2*(k:ℝ))^r*cost k*(1-(p:ℝ))^k ≤ C) :
    productMean (fun _ : Fin m => sampleCoin p hp) (fun z =>
      if 2*m*C+t ≤ ∑ v, quantity z v then 1 else 0) ≤
        Real.exp (-2*t^2/(m*(2*W)^2)) + n*(1-(p:ℝ))^(K+1) := by
  classical
  let f := fun (k : ℕ) => if k=0 then 0 else (1+2*(k:ℝ))^r*cost k
  have sum_bound (z : Fin m → Bool) :
      ∑ v, quantity z v ≤ eventWeight (fun v => f (incidentLabels e v).card) (survives e) z := by
    let deg := fun v => (incidentLabels e v).card
    obtain ⟨s,mem,ballSize,fiber⟩ := charge_bounds (remaining e z) (fun v => 2*deg v)
      (original_degree_bound e z) r
    have maps (v) (hv : v ∈ active e z) := surviving_ball hv r (mem v).1
    calc
      _ = ∑ v ∈ active e z, quantity z v := by
        symm
        exact Finset.sum_subset (subset_univ _) (fun v _ hv => zero z v hv)
      _ ≤ ∑ v ∈ active e z, cost (deg (s v)) := by
        apply Finset.sum_le_sum
        intro v hv
        exact localBound z v hv _ (fun u hu => by have h := (mem v).2 u hu; dsimp [deg] at *; omega) (ballSize v)
      _ ≤ ∑ w ∈ active e z, (((1+2*deg w)^r:ℕ):ℝ)*cost (deg w) :=
        charge_nonnegative s _ _ _ maps fiber (fun w => cost (deg w)) (fun w => nonneg _)
      _ ≤ _ := by
        unfold eventWeight
        simp only [mul_ite,mul_one,mul_zero]
        rw [← Finset.sum_filter]
        have subset : active e z ⊆ univ.filter (fun v => survives e v z=true) :=
          fun v hv => Finset.mem_filter.mpr ⟨mem_univ _,(Finset.mem_filter.mp hv).2⟩
        calc
          _ = ∑ w ∈ active e z, f (deg w) := by
            apply Finset.sum_congr rfl
            intro w hw
            obtain ⟨g,hg,gw⟩ := mem_coveredVertices.mp (Finset.mem_filter.mp hw).1
            obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
            have hpos : 0 < deg w := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,gw⟩⟩
            simp [f, Nat.ne_of_gt hpos]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subset (fun w _ _ => by
            dsimp [f,deg]; split
            · exact le_rfl
            · exact mul_nonneg (by positivity) (nonneg _))
  apply (product_mono (fun _ : Fin m => sampleCoin p hp) (f:=fun z =>
    if 2*m*C+t ≤ ∑ v, quantity z v then (1:ℝ) else 0) (g:=fun z =>
    if 2*m*C+t ≤ eventWeight (fun v => f (incidentLabels e v).card) (survives e) z then 1 else 0) ?_).trans
  · apply degree_moment_tail e p hp f K C W t hm hw ht hc
    · intro k; dsimp [f]; split
      · exact le_rfl
      · exact mul_nonneg (by positivity) (nonneg _)
    · simp [f]
    · intro k hk; by_cases h : k=0
      · simp [f,h,hw.le]
      · simpa [f,h] using cap k hk (Nat.pos_of_ne_zero h)
    · intro k hk; simpa [f,Nat.ne_of_gt hk] using supremum k hk
  · intro z; split_ifs <;> norm_num
    linarith [sum_bound z]

end MatchingPTAS.EndpointSample
