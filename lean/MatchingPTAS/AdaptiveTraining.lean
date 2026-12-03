import MatchingPTAS.TrainingHistory
import MatchingPTAS.TrainingResidual

/-! Conditional on the initial reference sample, the same error bound
holds along the entire adaptive run. The constants in the required
matching-number threshold are independent of the graph and horizon. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LocalPatterns Concentration LoadTransfer ClockHistory EndpointSample
open scoped Classical NNReal

structure StageScales (S floor : ℕ) (N : ℕ → ℕ) (D size : ℕ → ℚ) : Prop where
  minimum : ∀ i < S,floor≤N i
  multiplier : ∀ i < S,0 < size i
  positive : ∀ i < S,0 < D i
  close : ∀ i < S,3*(D i:ℝ)/4≤(D (i+1):ℝ)
  fourth : ∀ i < S,(N i:ℝ)/4≤(D (i+1):ℝ)
  top : ∀ i < S,(D (i+1):ℝ)≤(N i:ℝ)
  current : ∀ i < S,(N i:ℝ)/4≤(D i:ℝ)
  nextPos : ∀ i < S,0 < N (i+1)
  decreasing : ∀ i < S,N (i+1)≤N i
  rounded : ∀ i < S,(D (i+1):ℝ)≤((N (i+1)/2:ℕ):ℝ)

def scoreTest (a : ScoreParameters) (R d j : ℕ) (r : ℝ) (A : ℚ) (H G : Finset (Edge n))
    (rule : Fin n → Finset (Edge n) → ℚ) (code : Edge n ↪ Fin m) (N : ℕ → ℕ) (size D : ℕ → ℚ) : TrainingTest n m :=
  let t := fun i => dyadicCutoff a.exponent (N i)
  ⟨trainingConfig a R d rule N size D,G,H,code,t,N,fun i => D i,
   fun i => (size i:ℝ)*((N i:ℚ)/(A*t i):ℚ),fun i => a.outlierBound*r/(N i:ℝ)^j,
   2*j,r,fun w => score a.polynomial R d H w (rule w),stageWeight a.polynomial R d H rule⟩

def initialReferenceLaw (a : ScoreParameters) (R d j : ℕ) (p : ℝ≥0) (hp : p≤1)
    (F γ b : ℝ) (s : ℕ) : Prop :=
  ∀ {n u ℓ : ℕ} (edge : Fin u → Edge n) (r : ℝ), 0 < ℓ → (u:ℝ)≤F*r → b*(1+ℓ)^s≤r →
    ∀ (rule : (Fin u → Bool) → Fin n → Finset (Edge n) → ℚ) (_ : ∀ z w Q,rule z w Q=0 ∨ rule z w Q=1)
      (_ : ∀ z w,rule z w ∅=1),
      productMean (fun _ => sampleCoin p hp) (fun z => if ¬a.ready R d j ℓ r γ edge z (rule z) then 1 else 0)
        ≤ (3+5*n)*Real.exp (-(ℓ:ℝ))

theorem adaptive_training (R d j : ℕ) (p : ℝ≥0) (pos : 0 < p) (leOne : p≤1)
    {A : ℚ} (apos : 0 < A) {F γ : ℝ} (Fpos : 0 < F) (tol : 0 < γ) :
    ∃ (a : ScoreParameters) (floor : ℕ) (b : ℝ) (s : ℕ), 8≤a.exponent ∧ 0 < a.outlierBound ∧
    0 < b ∧ initialReferenceLaw a R d j p leOne F γ b s ∧
    ∀ {n m u S ℓ : ℕ} (N : ℕ → ℕ) (D size : ℕ → ℚ) (_ : StageScales S floor N D size)
      (_ : 2*n≤N 0) (G P : Finset (Edge n)) (_ : Feasible G P) (_ : ∀ Q,Feasible G Q → Q.card≤P.card)
      (edge : Fin u → Edge n) (z : Fin u → Bool) (rule : Fin n → Finset (Edge n) → ℚ),
    let r := (P.card:ℝ)
    let H := remaining edge z
    0 < ℓ → (u:ℝ)≤F*r → b*(1+ℓ)^s≤r → (∀ w Q,|rule w Q|≤1) → a.ready R d j ℓ r γ edge z rule →
    ∀ (xs : List (Edge n)) (_ : xs.Nodup) (_ : xs.toFinset⊆G) (_ : Disjoint H xs.toFinset) (code : Edge n ↪ Fin m),
    let X := scoreTest a R d j r A H G rule code N size D
    X.risk S 0 ⟨initial n,xs⟩ ≤ S*((1+2*n)*Real.exp (-(ℓ:ℝ)) + 2*(1+n)*Real.exp (-(ℓ:ℝ))) := by
  classical
  obtain ⟨a,hM,apos',outlier,first,est⟩ := acquisition_parameters R d j p pos leOne apos Fpos tol
  let E := max 3 a.squareBound
  let c := max 1 a.weightBound
  obtain ⟨floor,b,s,bpos,degree⟩ := residual_confidence (2*j) a.weightPower (le_max_left 3 a.squareBound)
    (zero_lt_one.trans_le (le_max_left 1 a.weightBound))
  let floor' := max a.minDegree (max floor ((2^a.exponent)^6))
  have gate {ℓ : ℕ} {r : ℝ} (h : (a.minRank+b)*(1+(ℓ:ℝ))^(max a.logPower s)≤r) :
      a.minRank*(1+ℓ)^a.logPower≤r ∧ b*(1+ℓ)^s≤r := by
    have ge : (1:ℝ)≤1+ℓ := le_add_of_nonneg_right (Nat.cast_nonneg _)
    constructor
    · exact (mul_le_mul (show a.minRank≤a.minRank+b by linarith) (pow_le_pow_right₀ ge (le_max_left _ _)) (by positivity) (by positivity)).trans h
    · exact (mul_le_mul (show b≤a.minRank+b by linarith) (pow_le_pow_right₀ ge (le_max_right _ _)) (by positivity) (by positivity)).trans h
  refine ⟨a,floor',a.minRank+b,max a.logPower s,hM,outlier,by positivity,?_,?_⟩
  · intro n u ℓ edge r hl size rank
    exact first edge r hl size (gate rank).1
  intro n m u S ℓ N D size scales start G P feas maxP edge z rule r H hl sparse rank bounded ready xs simple sub disj code X
  have gates := gate rank
  let t := fun i => dyadicCutoff a.exponent (N i)
  have grid i (hi : i < S) : (2^a.exponent)^6≤N i :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (scales.minimum i hi)
  have big i (hi : i < S) : 2≤t i := (by decide : 2≤6).trans (dyadic_cutoff_large (by omega) (grid i hi))
  have initialOk : X.Admissible 0 ⟨initial n,xs⟩ := by
    refine ⟨simple,sub,disj,by intro v;simp [initial],?_⟩
    exact starting_budget feas maxP ((Finset.filter_subset _ _).trans sub) X.weight start
  apply X.adaptive_risk S _ _ (by positivity) (by positivity) (fun i hi => Nat.zero_lt_two.trans_le (big i hi)) _ _ S 0 (by omega) _ initialOk
  · intro i hi cur valid
    let J := TrainingTest.liveGraph i cur
    have dis : Disjoint H J := valid.distinct.mono_right (Finset.filter_subset _ _)
    have rates := digit_rates (big i hi)
    let U := fun _ : Fin m => (univ : Finset (Fin (t i)))
    have loc := est edge r hl sparse gates.1 ((le_max_left a.minDegree _).trans (scales.minimum i hi))
      z J code rule bounded ready dis valid.budget U (fun _ => digits_nonempty (by have := big i hi;omega))
      (fun _ x => pairMark x) (fun _ => rates.1) (fun _ => rates.2.1)
    exact stored_increment_tail a R d j ℓ r rule N size D i (scales.multiplier i hi) cur.arrays H cur.unread
      valid.simple code A U (fun _ x => pairMark x) (fun _ _ => none) loc
  · intro i hi cur valid pair
    let U := fun _ : Fin m => (univ : Finset (Fin (t i)))
    have rates := digit_rates (big i hi)
    have weightBound (v : Fin n) : 1≤X.weight v ∧ X.weight v≤c*(1+ℓ)^a.weightPower :=
      ⟨le_add_of_nonneg_right (abs_nonneg _),(ready.maxWeight v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
    have sq : ∑ v,(X.weight v-1)^2≤E*r :=
      ready.square.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
    have limit : (X.cfg.degreeLimit i:ℝ)=((1/(t i:ℚ):ℚ):ℝ)*(D i:ℝ)/2 := by
      change ((1/(t i:ℚ)*D i/2:ℚ):ℝ)=_;push_cast;rfl
    have result := degree hM (((le_max_left _ _).trans (le_max_right _ _)).trans (scales.minimum i hi)) (grid i hi)
      hl gates.2 (by exact_mod_cast scales.positive i hi) (scales.close i hi) (scales.fourth i hi) (scales.top i hi)
      (scales.current i hi) (scales.nextPos i hi) (scales.decreasing i hi) (scales.rounded i hi)
      X.cfg i cur.arrays valid.stamp G P H feas maxP le_rfl cur.unread valid.simple valid.original code pair
      X.weight weightBound sq valid.budget limit U (fun _ => digits_nonempty (by have := big i hi;omega))
      (fun _ x => degreeMark x) (fun _ => rates.2.2.1) (fun _ => rates.2.2.2)
    unfold digitMean TrainingTest.thirdFault
    simp only [limit]
    exact result

end MatchingPTAS.SamplingDriver
