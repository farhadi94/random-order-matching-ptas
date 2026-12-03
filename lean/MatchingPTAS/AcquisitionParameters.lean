import MatchingPTAS.PhysicalStage
import MatchingPTAS.ReferenceReady
import MatchingPTAS.TrainingGraphBudget

/-! Parameter order for the initial reference sample and every later
estimator. One choice of constants works for all orders, graph sizes,
candidate subgraphs, and previously chosen binary eligibility rules. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns EndpointSample
open scoped NNReal Classical

structure ScoreParameters where
  polynomial : Polynomial ℚ
  support : ℕ
  exponent : ℕ
  minDegree : ℕ
  squareBound : ℝ
  weightBound : ℝ
  weightPower : ℕ
  momentBound : ℝ
  outlierBound : ℝ
  minRank : ℝ
  logPower : ℕ

def ScoreParameters.ready (a : ScoreParameters) (R d j ℓ : ℕ) (r γ : ℝ)
    (edge : Fin u → Edge n) (z : Fin u → Bool) (rule : Fin n → Finset (Edge n) → ℚ) :=
  ReferenceReady a.polynomial R d (R+2+a.exponent*(2*j+1)) ℓ r γ a.squareBound a.weightBound
    a.weightPower a.momentBound edge z rule

def stageTail (a : ScoreParameters) (R d j N ℓ : ℕ) (r : ℝ) (H J : Finset (Edge n))
    (rule : Fin n → Finset (Edge n) → ℚ) (code : Edge n ↪ Fin m) (A : ℚ)
    {T : Type} (rest : Fin m → Finset T) (phase : Fin m → T → Option Bool) : Prop :=
  let t := dyadicCutoff a.exponent N
  let q := 1/(t:ℚ)
  let f := rootedSquare a.polynomial R ((1+2*d)^R*d) rule
  let W := stageWeight a.polynomial R d H rule
  let bad := observedError H J code (R+2) a.support f q q ((N:ℚ)/(A*t))
  (∑ ω∈Fintype.piFinset rest, if a.outlierBound*r/(N:ℝ)^j ≤ eventWeight W bad (fun i => phase i (ω i))
    then (1:ℝ) else 0)/(Fintype.piFinset rest).card ≤ (1+2*n)*Real.exp (-(ℓ:ℝ))

theorem acquisition_parameters (R d j : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p≤1)
    {A : ℚ} (hA : 0<A) {F γ : ℝ} (hF : 0<F) (hγ : 0<γ) :
    ∃ a : ScoreParameters, 8≤a.exponent ∧ 0<a.minRank ∧ 0<a.outlierBound ∧
    (∀ {n u ℓ : ℕ} (edge : Fin u → Edge n) (r : ℝ), 0<ℓ → (u:ℝ)≤F*r → a.minRank*(1+ℓ)^a.logPower≤r →
      ∀ (rule : (Fin u → Bool) → Fin n → Finset (Edge n) → ℚ) (_ : ∀ z w Q,rule z w Q=0 ∨ rule z w Q=1)
        (_ : ∀ z w,rule z w ∅=1),
        productMean (fun _ => sampleCoin p hp') (fun z => if ¬a.ready R d j ℓ r γ edge z (rule z) then 1 else 0) ≤
          (3+5*n)*Real.exp (-(ℓ:ℝ))) ∧
    (∀ {n u m ℓ N : ℕ} (edge : Fin u → Edge n) (r : ℝ), 0<ℓ → (u:ℝ)≤F*r → a.minRank*(1+ℓ)^a.logPower≤r → a.minDegree≤N →
      ∀ (z : Fin u → Bool) (J : Finset (Edge n)) (code : Edge n ↪ Fin m) (rule : Fin n → Finset (Edge n) → ℚ),
        let H := remaining edge z
        let W := stageWeight a.polynomial R d H rule
        let q := 1/(dyadicCutoff a.exponent N:ℚ)
        (∀ w Q, |rule w Q|≤1) → a.ready R d j ℓ r γ edge z rule → Disjoint H J → GraphBudget J W N (2*j) r →
        ∀ {T : Type} (rest : Fin m → Finset T) (_ : ∀ i,(rest i).Nonempty) (phase : Fin m → T → Option Bool)
          (_ : ∀ i,(((rest i).filter (fun x => phase i x=some true)).card:ℝ)=(q:ℝ)*(rest i).card)
          (_ : ∀ i,(((rest i).filter (fun x => phase i x=some false)).card:ℝ)=(q:ℝ)*(rest i).card),
          stageTail a R d j N ℓ r H J rule code A rest phase) := by
  classical
  obtain ⟨P,E,c,h,hE,hc,initial⟩ := ready_probability R d p hp hp' hF hγ
  let E' := E+F+3
  obtain ⟨D,M,N₀,b₁,s₁,h8,hb₁,stage⟩ := physical_stage_accuracy P R ((1+2*d)^R*d) j h hA
    (E:=E') (by dsimp [E'];positivity) (zero_lt_one.trans_le hc)
  obtain ⟨C,b₂,s₂,hC,hb₂,before⟩ := initial (R+2+M*(2*j+1))
  obtain ⟨L,atStage⟩ := stage C
  let a : ScoreParameters := ⟨P,D,M,max 1 N₀,E,c,h,C,max 1 L,b₁+b₂,max s₁ s₂⟩
  have g {ℓ : ℕ} {r : ℝ} (gate : a.minRank*(1+ℓ)^a.logPower≤r) :
      b₁*(1+ℓ)^s₁≤r ∧ b₂*(1+ℓ)^s₂≤r := by
    have base : (1:ℝ)≤1+ℓ := le_add_of_nonneg_right (Nat.cast_nonneg _)
    constructor
    · exact (mul_le_mul (show b₁≤b₁+b₂ by linarith) (pow_le_pow_right₀ base (le_max_left _ _))
        (by positivity) (by positivity)).trans gate
    · exact (mul_le_mul (show b₂≤b₁+b₂ by linarith) (pow_le_pow_right₀ base (le_max_right _ _))
        (by positivity) (by positivity)).trans gate
  refine ⟨a,h8,by dsimp [a];positivity,zero_lt_one.trans_le (le_max_left _ _),?_,?_⟩
  · intro n u ℓ edge r hl size gate rule binary iso
    exact before edge r hl size (g gate).2 rule binary iso
  · intro n u m ℓ N edge r hl size gate start z J code rule H W q bound ready hj G T rest nonempty phase t₁ t₂
    have rn : 0≤r := le_trans (by positivity : 0≤b₁*(1+(ℓ:ℝ))^s₁) (g gate).1
    have np : (1:ℝ)≤N := by exact_mod_cast (le_max_left 1 N₀).trans start
    have cardH : H.card≤u := (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (Finset.card_image_le.trans_eq (Finset.card_fin u))
    have maxH : (H.card:ℝ)≤F*r*N := (Nat.cast_le.mpr cardH).trans
      (size.trans (le_mul_of_one_le_right (mul_nonneg hF.le rn) np))
    have mt : ((H∪J).card:ℝ)≤E'*r*N := by
      have union : ((H∪J).card:ℝ)≤(H.card:ℝ)+J.card := by exact_mod_cast Finset.card_union_le H J
      dsimp [E'];nlinarith only [union,maxH,G.size,mul_nonneg (mul_nonneg hE.le rn) (np.trans' zero_le_one)]
    have enlarged : E*r≤E'*r := by dsimp [E']; nlinarith only [mul_nonneg hF.le rn,rn]
    have tail := atStage r ((le_max_right _ _).trans start) hl (g gate).1 edge z J hj mt ready.moment code rule bound W
      (fun v => ⟨by dsimp [W,stageWeight]; exact le_add_of_nonneg_right (abs_nonneg _),ready.maxWeight v⟩) (ready.square.trans enlarged)
      G.heavy rest nonempty phase t₁ t₂
    let val := fun (ω : Fin m → T) => eventWeight W (observedError H J code (R+2) D (rootedSquare P R ((1+2*d)^R*d) rule) q q
      ((N:ℚ)/(A*dyadicCutoff M N))) (fun i => phase i (ω i))
    let measure := fun U : ℝ => (∑ ω∈Fintype.piFinset rest, if U*r/(N:ℝ)^j≤val ω then (1:ℝ) else 0)/(Fintype.piFinset rest).card
    change measure (max 1 L) ≤ _
    change measure L ≤ _ at tail
    apply le_trans _ tail
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum; intro ω _
    have thresh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 L) rn) (by positivity : 0≤(N:ℝ)^j)
    split_ifs <;> try norm_num
    linarith

end MatchingPTAS.Concentration
