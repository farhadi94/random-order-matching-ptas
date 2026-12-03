import MatchingPTAS.SamplingLowStep
import MatchingPTAS.DegreeObservation
import MatchingPTAS.StageProjection

/-! The degree test on a physical clock window bounds both residual heavy
degree and erroneous removals. Projection onto the current edges keeps the
confidence threshold proportional to matching number. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns

def lowVertices (H : Finset (Edge n)) (D : ℝ) := univ.filter fun v =>
  0<(incident H v).card ∧ ((incident H v).card:ℝ)≤D/4

def residualCharge (H : Finset (Edge n)) (w : Fin n → ℝ) (d : ℝ) :=
  ∑ v ∈ univ.filter (fun v => d < ((incident H v).card:ℝ)),w v*(incident H v).card

theorem third_window_confidence (j h : ℕ) {E c : ℝ} (hE : 0<E) (hc : 0<c) :
    ∃ (N₀ : ℕ) (b : ℝ) (s : ℕ), 0<b ∧ ∀ {n m u M N ℓ : ℕ} {r D d : ℝ},
      8≤M → N₀≤N → (2^M)^6≤N → 0<ℓ → b*(1+ℓ)^s≤r → 0<D → 3*D/4≤d → N/4≤d → d≤N → N/4≤D →
      ∀ (e : Fin u ↪ Edge n) (_ : 0<u) (_ : (u:ℝ)≤E*r*N) (code : Edge n ↪ Fin m)
        (w : Fin n → ℝ) (_ : ∀ v,0≤w v ∧ w v≤c*(1+ℓ)^h) (_ : ∑ v,(w v-1)^2≤E*r),
        let q := 1/(dyadicCutoff M N:ℚ)
        let t := (q:ℝ)*D/2
        ∀ {T : Type} (rest : Fin m → Finset T) (_ : ∀ i,(rest i).Nonempty) (phase : Fin m → T → Option Bool)
          (_ : ∀ i,((rest i).filter (fun x => phase i x=some true)).card=0)
          (_ : ∀ i,(((rest i).filter (fun x => phase i x=some false)).card:ℝ)=(q:ℝ)*(rest i).card),
          let L := lowVertices (univ.map e) D
          let z := fun (ω : Fin m → T) i => phase (code (e i)) (ω (code (e i)))
          (∑ ω∈Fintype.piFinset rest, if r/(N:ℝ)^j ≤ residualCharge (physicalNext e (z ω) t) w d ∨
            r/(N:ℝ)^j ≤ ((L.filter (fun v => t < ((incident (thirdObserved e (z ω)) v).card:ℝ))).card:ℝ)
            then (1:ℝ) else 0)/(Fintype.piFinset rest).card ≤ 2*(1+n)*Real.exp (-(ℓ:ℝ)) := by
  classical
  obtain ⟨N₁,b₁,s₁,hb₁,high⟩ := degree_step_confidence j h hE hc
  obtain ⟨N₂,b₂,s₂,hb₂,low⟩ := low_step_confidence j hE
  refine ⟨max N₁ N₂,b₁+b₂,max s₁ s₂,by positivity,?_⟩
  intro n m u M N ℓ r D d hM start grid hl gate Dp Dd nd du DN e hu size code w hw sq q t T rest nonempty phase first second L z
  have base : (1:ℝ)≤1+ℓ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have g₁ : b₁*(1+(ℓ:ℝ))^s₁≤r := (mul_le_mul (show b₁≤b₁+b₂ by linarith)
    (pow_le_pow_right₀ base (le_max_left _ _)) (by positivity) (by positivity)).trans gate
  have g₂ : b₂*(1+(ℓ:ℝ))^s₂≤r := (mul_le_mul (show b₂≤b₁+b₂ by linarith)
    (pow_le_pow_right₀ base (le_max_right _ _)) (by positivity) (by positivity)).trans gate
  let l := fun i => (e i).lo
  let p := fun i => (e i).hi
  have iddeg v : (incident (univ.map e) v).card = (incidentEdges l p v).card := by
    rw [incidence_map,card_map];rfl
  have lowDeg v (hv : v∈L) := (Finset.mem_filter.mp hv).2
  have spec v (hv : v∈L) : 0<(incidentEdges l p v).card ∧ ((incidentEdges l p v).card:ℝ)≤D/4 := by
    simpa only [← iddeg] using lowDeg v hv
  obtain ⟨hp,hp',H⟩ := high hM ((le_max_left _ _).trans start) grid hl g₁ Dp Dd nd du l p hu size w hw sq
  obtain ⟨_,_,B⟩ := low hM ((le_max_right _ _).trans start) grid hl g₂ DN l p hu size L spec
  change q ≤ 1 at hp'
  change 0 < q at hp
  let μ := phaseLaw 0 q le_rfl hp.le (by simpa only [zero_add] using hp')
  let err := r/(N:ℝ)^j
  let S := fun a => residualCharge (physicalNext e a t) w d
  let F := fun a => ((L.filter (fun v => t<((incident (thirdObserved e a) v).card:ℝ))).card:ℝ)
  let fail := fun a => if err≤S a ∨ err≤F a then (1:ℝ) else 0
  let embed := e.trans code
  change (∑ ω∈Fintype.piFinset rest,fail (fun i => phase (embed i) (ω (embed i))))/_ ≤ _
  have law := ClockHistory.two_interval_law rest nonempty phase 0 q le_rfl hp.le (by simpa only [zero_add] using hp')
    (by intro i; simp [first]) second (fun y => fail (fun i => y (embed i)))
  rw [law,coordinate_projection]
  have h : productMean (fun _ : Fin u => μ) (fun a => if err≤S a then 1 else 0) ≤ (1+n)*Real.exp (-(ℓ:ℝ)) := by
    simpa only [μ,err,S,t,l,p,residualCharge,high_charge_physical,Fintype.card_fin] using H
  have lo : productMean (fun _ : Fin u => μ) (fun a => if err≤F a then 1 else 0) ≤ (1+n)*Real.exp (-(ℓ:ℝ)) := by
    simpa only [μ,err,F,t,l,p,observed_degree,Fintype.card_fin] using B
  have union := product_mono (fun _ : Fin u => μ) (f:=fail) (g:=fun a =>
    (if err≤S a then (1:ℝ) else 0)+(if err≤F a then 1 else 0)) (by intro a; dsimp only [fail];split_ifs <;> grind)
  rw [product_add] at union
  exact union.trans ((add_le_add h lo).trans_eq (by ring))

end MatchingPTAS.Concentration
