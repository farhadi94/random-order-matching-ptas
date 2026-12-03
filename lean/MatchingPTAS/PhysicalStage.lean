import MatchingPTAS.StageExceptionalMass
import MatchingPTAS.StageClockLaw

/-! One estimation stage on the actual clock transcript. The observed graph
enters without any degree cutoff. The only input from a preceding degree
test is the weighted sum of degrees above its threshold. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns EndpointSample

theorem physical_stage_accuracy (P : Polynomial ℚ) (R K j h : ℕ) {A : ℚ} (hA : 0<A)
    {E c : ℝ} (hE : 0<E) (hc : 0<c) :
    ∃ (D M N₀ : ℕ) (b : ℝ) (s : ℕ), 8≤M ∧ 0<b ∧
    ∀ (C : ℝ), ∃ L : ℝ, ∀ {n m v N ℓ : ℕ} (r : ℝ),
      N₀≤N → 0<ℓ → b*(1+ℓ)^s≤r →
      let t := dyadicCutoff M N
      let q := 1/(t:ℚ)
      ∀ (edge : Fin v → Edge n) (z₀ : Fin v → Bool) (J : Finset (Edge n)),
        let H := remaining edge z₀
        let Y := highVertices J (N/2)
        Disjoint H J → ((H∪J).card:ℝ)≤E*r*N →
        (∑ w ∈ active edge z₀,((1+2*(incidentLabels edge w).card:ℕ):ℝ)^(R+2+M*(2*j+1)))≤C*r →
        ∀ (code : Edge n ↪ Fin m) (rule : Fin n → Finset (Edge n) → ℚ) (_ : ∀ w Q,|rule w Q|≤1)
          (W : Fin n → ℝ) (_ : ∀ w,1≤W w ∧ W w≤c*(1+ℓ)^h) (_ : ∑ w,(W w-1)^2≤E*r)
          (_ : (∑ w∈Y,W w*(incident J w).card)*(N:ℝ)^(2*j)≤r),
          ∀ {T : Type} (rest : Fin m → Finset T) (_ : ∀ i,(rest i).Nonempty) (phase : Fin m → T → Option Bool)
            (_ : ∀ i,(((rest i).filter (fun x => phase i x=some true)).card:ℝ)=(q:ℝ)*(rest i).card)
            (_ : ∀ i,(((rest i).filter (fun x => phase i x=some false)).card:ℝ)=(q:ℝ)*(rest i).card),
            let f := rootedSquare P R K rule
            let bad := observedError H J code (R+2) D f q q ((N:ℚ)/(A*t))
            (∑ ω ∈ Fintype.piFinset rest, if L*r/(N:ℝ)^j ≤ eventWeight W bad (fun i => phase i (ω i)) then (1:ℝ) else 0) /
              (Fintype.piFinset rest).card ≤ (1+2*n)*Real.exp (-(ℓ:ℝ)) := by
  classical
  obtain ⟨D,M,N₀,b,s,h8,hb,step⟩ := full_stage_confidence P R K j h hA hE hc
  refine ⟨D,M,max N₀ 1,b,s,h8,hb,?_⟩
  intro C
  let cw := (3*(2+2^(M*(2*j+1))*C)+E)/2
  refine ⟨1+cw,?_⟩
  intro n m v N ℓ r start hl gate t q edge z₀ J H Y disj size moment code rule binary W hw sq heavy T rest pos phase first second f bad
  have np : 0<N := lt_of_lt_of_le (by omega : 0<max N₀ 1) start
  have capH (w) : (incident (crop J Y) w).card≤N/2 := by
    dsimp only [Y]; rw [crop_eq_trim]; exact trim_degree J _ _
  have capN (w) : (neighbors (crop J Y) w).card≤N :=
    (neighbors_card_le_twice_incident _ _).trans ((Nat.mul_le_mul_left 2 (capH w)).trans (by omega))
  obtain ⟨hn,hab,tail⟩ := step r ((le_max_left _ _).trans start) hl gate H J disj size Y
    (fun w => (capH w).trans (Nat.div_le_self _ _)) capN code rule binary W
    (fun w => ⟨zero_le_one.trans (hw w).1,(hw w).2⟩) sq
  have unweighted : (∑ w∈Y,((incident J w).card:ℝ))*(N:ℝ)^(2*j)≤r := by
    refine le_trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun w _ => ?_)) (by positivity)) heavy
    simpa using mul_le_mul_of_nonneg_right (hw w).1 (Nat.cast_nonneg (α:=ℝ) (incident J w).card)
  let S := cropExceptions H J (highVertices H t) Y (R+2)
  have charged : (∑ w∈S,W w)*(N:ℝ)^j≤cw*r :=
    stage_exceptional_mass edge z₀ J Y (R+2) M N j (by omega) np capN W unweighted moment sq
  have npp : 0<(N:ℝ)^j := pow_pos (Nat.cast_pos.mpr np) _
  have threshold : r/(N:ℝ)^j + ∑ w∈S,W w ≤ (1+cw)*r/(N:ℝ)^j := by
    rw [le_div_iff₀ npp,add_mul,div_mul_cancel₀ _ npp.ne']
    linarith only [charged]
  let μ := fun _ : Fin m => phaseLaw q q hn hn hab
  let fail := fun z => if (1+cw)*r/(N:ℝ)^j ≤ eventWeight W bad z then (1:ℝ) else 0
  change (∑ ω∈Fintype.piFinset rest, fail (fun i => phase i (ω i)))/_ ≤ _
  rw [ClockHistory.two_interval_law rest pos phase q q hn hn hab first second fail]
  apply le_trans _ tail
  apply product_mono μ
  intro z
  change (if (1+cw)*r/(N:ℝ)^j ≤ eventWeight W bad z then (1:ℝ) else 0) ≤
    if r/(N:ℝ)^j + ∑ w∈S,W w ≤ eventWeight W bad z then 1 else 0
  split_ifs with h₁ h₂ <;> try norm_num
  exact h₂ (threshold.trans h₁)

end MatchingPTAS.Concentration
