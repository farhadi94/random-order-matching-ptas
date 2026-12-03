import MatchingPTAS.CausalOuterChance
import MatchingPTAS.SamplingGroupedCoins
import MatchingPTAS.SamplingPatternTail

/-! The fair random bits used by the outer seed and cut are sampled as a
probability kernel. Any later continuation may depend on both. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Improvement Concentration OuterCut PriceRound
open scoped Classical
variable {n : ℕ}

def fairVertices (n : ℕ) : PMF (Fin n → Bool) :=
  coinLaw (fun _=>(1/2:ℚ)) (by intro;norm_num)

theorem fairVertices_mean (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    oneMean (fairVertices n) f=productMean (fun _=>fair) f := by
  rw [productMean_explicit]
  unfold oneMean
  apply sum_congr rfl
  intro z _
  have m : maskMass (fun _ : Fin n=>(1/2:ℚ)) z=(1/2:ℚ)^n := by
    have each (i : Fin n) : Sampling.coin (1/2) (z i)=1/2 := by cases z i <;> norm_num [Sampling.coin]
    simp only [maskMass,each,prod_const,card_univ,Fintype.card_fin]
  rw [show (fairVertices n) z=ENNReal.ofReal ((maskMass (fun _ : Fin n=>(1/2:ℚ)) z):ℝ) from rfl,m,
    ENNReal.toReal_ofReal (by positivity)]
  simp [fair,fairBit_mass]

def outerLottery (n : ℕ) : ℕ → PMF (List (Fin n → Bool) × (Fin n → Bool))
  | 0=>(fairVertices n).map (fun χ=>([],χ))
  | T+1=>(fairVertices n).bind fun z=>(outerLottery n T).map (fun p=>(z::p.1,p.2))

private theorem finite_event_m {α : Type*} (p : PMF α) (A : Set α) : p.toOuterMeasure A≠⊤ := by
  rw [PMF.toOuterMeasure_apply];exact p.tsum_coe_indicator_ne_top A

theorem finite_bind_event {α γ : Type*} [Fintype α] (p : PMF α) (q : α → PMF γ) (A : Set γ) :
    ((p.bind q).toOuterMeasure A).toReal=oneMean p (fun x=>((q x).toOuterMeasure A).toReal) := by
  rw [PMF.toOuterMeasure_bind_apply,tsum_fintype,
    ENNReal.toReal_sum (fun x _=>ENNReal.mul_ne_top (p.apply_ne_top x) (finite_event_m _ _))]
  simp [oneMean,ENNReal.toReal_mul]

theorem finite_event_mean {α : Type*} [Fintype α] (p : PMF α) (A : Set α) :
    (p.toOuterMeasure A).toReal=oneMean p (fun x=>if x∈A then 1 else 0) := by
  rw [PMF.toOuterMeasure_apply,tsum_fintype,
    ENNReal.toReal_sum (fun x _=>by by_cases h : x∈A <;> simp [h,p.apply_ne_top])]
  apply sum_congr rfl;intro x _
  by_cases h : x∈A <;> simp [h]

theorem outerLottery_event (n T : ℕ) (A : Set (List (Fin n → Bool) × (Fin n → Bool))) :
    ((outerLottery n T).toOuterMeasure A).toReal =
      tapeMean T (fun zs=>productMean (fun _=>fair) (fun χ=>if (zs,χ)∈A then 1 else 0)) := by
  induction T generalizing A with
  | zero=>
    rw [outerLottery,PMF.toOuterMeasure_map_apply,finite_event_mean,fairVertices_mean]
    rfl
  | succ T ih=>
    rw [outerLottery,finite_bind_event,fairVertices_mean]
    change productMean _ _=productMean _ _
    congr 1;funext z
    rw [PMF.toOuterMeasure_map_apply,ih]
    rfl

theorem weighted_probability {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (c : ℝ)
    (bound : ∀i∈p.support,f i≤c) : oneMean p f≤c := by
  have total : (∑i,(p i).toReal)=1 := by
    have normalized:=p.tsum_coe
    rw [tsum_fintype] at normalized
    rw [←ENNReal.toReal_sum (fun x _=>p.apply_ne_top x),normalized,ENNReal.toReal_one]
  calc
    _ ≤ ∑i,(p i).toReal*c := by
      apply sum_le_sum;intro i _
      by_cases hi : i∈p.support
      · exact mul_le_mul_of_nonneg_left (bound i hi) ENNReal.toReal_nonneg
      · simp [(p.apply_eq_zero_iff i).mpr hi]
    _ = c := by rw [←sum_mul,total,one_mul]

/-- Conditional bad-cut tail. The past may determine the entire sparse
graph and its degree censor before the independent fair seed tape and cut
are drawn. All future adaptive processing is an arbitrary kernel on the
cut and the tape. The bound also charges the physical outer censor errors. -/
theorem conditioned_outer_risk (ε : ℝ) (he : 0<ε) (W : ℕ) (hW : 0<W) :
    ∃κ c : ℝ,0<κ ∧ 0<c ∧ ∀d : ℕ,∃L T : ℕ,∃b : ℝ,0<b ∧
    ∀{n : ℕ} {H Γ : Type} [Fintype H] (past : PMF H)
      (G P : Finset (Edge n)) (w : Edge n → ℕ) (K B : H → Finset (Edge n)) (exception : Set H)
      (future : H → (List (Fin n → Bool) × (Fin n → Bool)) → PMF Γ) (E : Set Γ),
      Feasible G P → mass w P=opt G w → 0<mass w P → (∀e∈G,1≤w e ∧ w e≤W) →
      (∀h∈past.support,h∉exception →
        B h⊆K h ∧ K h⊆G ∧ (∀v,(closedNeighborhood (B h) v).card≤d+1) ∧
        opt (K h) w≤opt (B h) w+(κ/8)*mass w P) →
      (∀h∈past.support,h∉exception → ∀z,outerReady G (K h) (seedOutput (B h) w L ∅ z.1) P w z.2 ε κ →
        ∀v∈(future h z).support,v∉E) →
      ((past.bind fun h=>(outerLottery n T).bind (future h)).toOuterMeasure E).toReal≤
        (past.toOuterMeasure exception).toReal+T*Real.exp (-b*mass w P)+Real.exp (-c*mass w P) := by
  obtain ⟨κ,c,hk,hc,next⟩:=outer_ready_probability ε he W hW
  refine ⟨κ,c,hk,hc,?_⟩; intro d
  obtain ⟨L,T,b,hb,prob⟩:=next d
  refine ⟨L,T,b,hb,?_⟩
  intro n H Γ _ past G P w K B exception future E feasible optimum positive bounded regular route
  let base:=(T:ℝ)*Real.exp (-b*mass w P)+Real.exp (-c*mass w P)
  have base0 : 0≤base := by dsimp [base];positivity
  let tail:=fun h=>(outerLottery n T).bind (future h)
  have one (h) (hp : h∈past.support) : ((tail h).toOuterMeasure E).toReal≤(if h∈exception then 1 else 0)+base := by
    by_cases exc : h∈exception
    · rw [if_pos exc]
      have total : (tail h).toOuterMeasure Set.univ=1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)
      have le := ENNReal.toReal_mono (finite_event_m (tail h) Set.univ)
        ((tail h).toOuterMeasure_mono (Set.subset_univ _ ) : (tail h).toOuterMeasure E ≤ _)
      rw [total,ENNReal.toReal_one] at le
      linarith
    · rw [if_neg exc,zero_add]
      obtain ⟨sub,valid,deg,loss⟩:=regular h hp exc
      let bad : Set (List (Fin n → Bool) × (Fin n → Bool)):={z|¬outerReady G (K h) (seedOutput (B h) w L ∅ z.1) P w z.2 ε κ}
      have inc : (tail h).toOuterMeasure E≤(outerLottery n T).toOuterMeasure bad := by
        rw [show (tail h).toOuterMeasure E=∑'z,outerLottery n T z*(future h z).toOuterMeasure E from PMF.toOuterMeasure_bind_apply ..,
          PMF.toOuterMeasure_apply]
        apply ENNReal.tsum_le_tsum
        intro z
        by_cases zz : z∈bad
        · rw [Set.indicator_of_mem zz]
          have full : (future h z).toOuterMeasure Set.univ=1 :=
            (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)
          have le : (future h z).toOuterMeasure E≤1 := full ▸ (future h z).toOuterMeasure_mono (Set.subset_univ _)
          exact mul_le_of_le_one_right' le
        · rw [Set.indicator_of_notMem zz]
          have emptyMass : (future h z).toOuterMeasure E=0 := by
            apply (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr
            apply Set.disjoint_left.mpr
            intro x hx he
            exact route h hp exc z (not_not.mp zz) x hx he
          simp [emptyMass]
      have mag:=ENNReal.toReal_mono (finite_event_m _ _) inc
      rw [outerLottery_event] at mag
      apply mag.trans
      apply le_trans _ (prob G (K h) (B h) P w sub valid feasible optimum bounded deg positive loss)
      apply tape_mono
      intro zs
      apply product_mono
      intro χ
      by_cases good : outerReady G (K h) (seedOutput (B h) w L ∅ zs) P w χ ε κ <;> simp [bad,good]
  rw [finite_bind_event,finite_event_mean]
  rw [add_assoc]
  change oneMean past _≤oneMean past (fun h=>if h∈exception then 1 else 0)+base
  have adj : oneMean past (fun h=>((tail h).toOuterMeasure E).toReal-(if h∈exception then 1 else 0))≤base :=
    weighted_probability past _ _ (fun h hp=>by linarith only [one h hp])
  simp only [oneMean,mul_sub,sum_sub_distrib] at adj ⊢
  linarith only [adj]

end MatchingPTAS.CausalCall
