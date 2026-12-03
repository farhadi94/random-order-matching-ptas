import MatchingPTAS.AdaptiveTraining
import MatchingPTAS.TrainingTape
import MatchingPTAS.TrainingGeometry

/-! Choose the entire schedule before seeing the graph. The only failure
events here are the initial reference test and deviations of the actual
arrays and residual graphs along the sampled trajectory. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LocalPatterns Concentration LoadTransfer ClockHistory EndpointSample
open scoped Classical NNReal

private theorem coin_const (p : ℝ≥0) (hp : p≤1) (u : ℕ) (c : ℝ) :
    productMean (fun _ : Fin u => sampleCoin p hp) (fun _ => c)=c := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change oneMean (sampleCoin p hp) (fun _ => productMean (fun _ : Fin u => sampleCoin p hp) (fun _ => c))=c
    rw [show (fun _ : Bool => productMean (fun _ : Fin u => sampleCoin p hp) (fun _ => c))=(fun _ => c) from funext (fun _ => ih)]
    simp only [oneMean,Fintype.sum_bool,sampleCoin,PMF.ofFintype_apply,cond_true,cond_false,ENNReal.coe_toReal,NNReal.coe_sub hp]
    push_cast;ring

theorem joint_training_schedule (R d j : ℕ) (p : ℝ≥0) (pos : 0 < p) (leOne : p≤1)
    {A θ : ℚ} (apos : 0 < A) (slow : 0 < θ) (small : θ≤1/3)
    {F γ : ℝ} (Fpos : 0 < F) (tol : 0 < γ) :
    ∃ (a : ScoreParameters) (floor : ℕ) (b : ℝ) (s : ℕ),
    8≤a.exponent ∧ 0 < a.outlierBound ∧ 0 < b ∧ ∀ B : ℚ, 2≤B → (floor:ℚ)≤B →
    ∃ (ρ : ℚ) (k : ℕ), ρ=1+θ/2^a.exponent ∧ 1 < ρ ∧ 1 < ρ^a.exponent ∧ ρ^a.exponent≤1+θ ∧
    (∀ top : ℕ,(top:ℚ)≤horizonDegree a.exponent (k*(1+Nat.log 2 top)+1) B ρ 0) ∧
    ∀ {n m u ℓ : ℕ} (top : ℕ) (_ : n≤top) (G P : Finset (Edge n))
      (_ : Feasible G P) (_ : ∀ Q, Feasible G Q → Q.card≤P.card) (edge : Fin u → Edge n),
    let r := (P.card:ℝ)
    let S := k*(1+Nat.log 2 top)
    let D := horizonDegree a.exponent (S+1) B ρ
    let N := fun i => degreeBound (D i)
    0 < ℓ → (u:ℝ)≤F*r → b*(1+ℓ)^s≤r →
    ∀ (size : ℕ → ℚ) (_ : ∀ i < S,0 < size i) (code : Edge n ↪ Fin m)
      (rule : (Fin u → Bool) → Fin n → Finset (Edge n) → ℚ) (_ : ∀ z w Q,rule z w Q=0 ∨ rule z w Q=1)
      (_ : ∀ z w,rule z w ∅=1) (xs : (Fin u → Bool) → List (Edge n)) (_ : ∀ z,(xs z).Nodup)
      (_ : ∀ z,(xs z).toFinset⊆G) (_ : ∀ z,Disjoint (remaining edge z) (xs z).toFinset),
    let X := fun z => scoreTest a R d j r A (remaining edge z) G (rule z) code N size D
    productMean (fun _ => sampleCoin p leOne) (fun z => if a.ready R d j ℓ r γ edge z (rule z) then
      (X z).tapeMean S 0 (fun ω => if (X z).deviates S 0 ⟨initial n,xs z⟩ ω then 1 else 0) else 1) ≤
      (3+5*n)*Real.exp (-(ℓ:ℝ))+S*((1+2*n)*Real.exp (-(ℓ:ℝ))+2*(1+n)*Real.exp (-(ℓ:ℝ))) := by
  classical
  obtain ⟨a,floor,b,s,hM,outlier,bpos,initialLaw,run⟩ := adaptive_training R d j p pos leOne apos Fpos tol
  refine ⟨a,floor,b,s,hM,outlier,bpos,?_⟩
  intro B Bbig Bfloor
  obtain ⟨ρ,k,fixed,rho,power,ratio,geom⟩ := usable_horizon a.exponent floor (by omega) slow small Bbig Bfloor
  refine ⟨ρ,k,fixed,rho,power,ratio,fun top => (geom top).1,?_⟩
  intro n m u ℓ top ntop G P feas maxP edge r S D N hl sparse rank size positive code rule binary iso xs nodup original disj X
  obtain ⟨start,last,step⟩ := geom top
  have ini : 2*n≤N 0 := by
    have lo : (n:ℚ)≤D 0 := (by exact_mod_cast ntop : (n:ℚ)≤top).trans start
    exact Nat.mul_le_mul_left 2 (by exact_mod_cast lo.trans (Nat.le_ceil (D 0)))
  have sc : StageScales S floor N D size := by
    constructor
    · intro i hi;exact (step i (by omega)).2.1
    · exact positive
    · intro i hi;exact (step i (by omega)).2.2.1
    · intro i hi;exact (step i (by omega)).2.2.2.1
    · intro i hi;exact (step i (by omega)).2.2.2.2.1
    · intro i hi;exact (step i (by omega)).2.2.2.2.2.1
    · intro i hi;exact (step i (by omega)).2.2.2.2.2.2.1
    · intro i hi;exact (step i (by omega)).2.2.2.2.2.2.2.1
    · intro i hi;exact (step i (by omega)).2.2.2.2.2.2.2.2.1
    · intro i hi;exact (step i (by omega)).2.2.2.2.2.2.2.2.2
  let fail := fun z => ¬a.ready R d j ℓ r γ edge z (rule z)
  let bound := (S:ℝ)*((1+2*n)*Real.exp (-(ℓ:ℝ))+2*(1+n)*Real.exp (-(ℓ:ℝ)))
  have nn : 0≤bound := by dsimp [bound];positivity
  have event (z) (good : ¬fail z) :
      (X z).tapeMean S 0 (fun t => if (X z).deviates S 0 ⟨initial n,xs z⟩ t then 1 else 0) ≤ bound := by
    rw [(X z).first_failure_law S 0 _ (fun i _ _ => by change 0 < 2^_;positivity)]
    have br w Q : |rule z w Q|≤1 := by rcases binary z w Q with h|h <;> simp [h]
    exact run N D size sc ini G P feas maxP edge z (rule z) hl sparse rank br (not_not.mp good)
      (xs z) (nodup z) (original z) (disj z) code
  let μ := fun _ : Fin u => sampleCoin p leOne
  apply le_trans (b:=productMean μ (fun z => (if fail z then (1:ℝ) else 0)+bound))
  · apply product_mono;intro z
    by_cases hg : a.ready R d j ℓ r γ edge z (rule z)
    · simpa [fail,hg] using event z (not_not.mpr hg)
    · simp [fail,hg,nn]
  · rw [product_add,coin_const]
    exact add_le_add (initialLaw edge r hl sparse rank rule binary iso) le_rfl

end MatchingPTAS.SamplingDriver
