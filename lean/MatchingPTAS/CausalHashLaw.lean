import MatchingPTAS.SamplingAcquisitionConfidence
import MatchingPTAS.SamplingGroupedCoins
import MatchingPTAS.CausalCallAcquisition
import MatchingPTAS.CausalSeriesEvents

/-! Uniform training histories followed by the actual independent rational
tickets on original edge labels. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset SamplingDriver Acquisition Sampling Concentration LoadTransfer Resources PriceRound Price
open scoped Classical ENNReal
variable {n k cap W : ℕ}

theorem visible_rate_valid (cfg : Config n) (N : ℕ) (d : Input n) (nonneg : ∀i,0≤cfg.size i)
    (e : Edge n) : 0≤arrivalBias cfg N d.training e ∧ arrivalBias cfg N d.training e≤1 := by
  unfold arrivalBias biasFromStamps
  have h : 0≤departureMass N (fun v : Fin n=>(run cfg d.training N).stamp[v.val]) cfg.size e :=
    sum_nonneg (fun i _=>nonneg i)
  dsimp only
  split_ifs <;> simp [h]

private theorem finite_event {α : Type*} (p : PMF α) (A : Set α) : p.toOuterMeasure A≠⊤ := by
  rw [PMF.toOuterMeasure_apply];exact p.tsum_coe_indicator_ne_top A

theorem coin_event {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℚ)
    (valid : ∀e,0≤p e ∧ p e≤1) (A : Set (α → Bool)) :
    ((coinLaw p valid).toOuterMeasure A).toReal=(Sampling.mean p (fun t=>if t∈A then 1 else 0):ℝ) := by
  rw [←oneMean_coinLaw p valid (fun t=>if t∈A then 1 else 0)]
  let μ:=coinLaw p valid
  rw [PMF.toOuterMeasure_apply,tsum_fintype]
  change (∑t,A.indicator (⇑μ) t).toReal=_
  rw [ENNReal.toReal_sum (fun t _=>by by_cases h : t∈A <;> simp [h,μ.apply_ne_top])]
  apply sum_congr rfl;intro t _
  by_cases h : t∈A <;> simp [h,μ]

def afterHash {Ω Γ : Type*} [DecidableEq Ω] (worlds : Finset Ω) (nonempty : worlds.Nonempty)
    (cfg : Ω → Config n) (N : ℕ) (d : Ω → Input n) (nonneg : ∀ω i,0≤(cfg ω).size i)
    (trace : Ω → (Edge n → Bool) → Γ) : PMF Γ :=
  (PMF.uniformOfFinset worlds nonempty).bind fun ω=>
    (coinLaw (arrivalBias (cfg ω) N (d ω).training) (visible_rate_valid _ _ _ (nonneg ω))).map (trace ω)

theorem afterHash_event {Ω Γ : Type*} [DecidableEq Ω] (worlds : Finset Ω) (nonempty : worlds.Nonempty)
    (cfg : Ω → Config n) (N : ℕ) (d : Ω → Input n) (nonneg : ∀ω i,0≤(cfg ω).size i)
    (trace : Ω → (Edge n → Bool) → Γ) (A : Set Γ) :
    ((afterHash worlds nonempty cfg N d nonneg trace).toOuterMeasure A).toReal=
      (∑ω∈worlds,(Sampling.mean (arrivalBias (cfg ω) N (d ω).training)
        (fun t=>if trace ω t∈A then 1 else 0):ℝ))/worlds.card := by
  let μ:=PMF.uniformOfFinset worlds nonempty
  let ν:=fun ω=>(coinLaw (arrivalBias (cfg ω) N (d ω).training) (visible_rate_valid _ _ _ (nonneg ω))).map (trace ω)
  change ((μ.bind ν).toOuterMeasure A).toReal=_
  rw [PMF.toOuterMeasure_bind_apply,tsum_eq_sum (s:=worlds) (fun ω h=>by
    rw [show μ ω=0 from PMF.uniformOfFinset_apply_of_notMem nonempty h,zero_mul])]
  rw [ENNReal.toReal_sum (fun ω _=>ENNReal.mul_ne_top (μ.apply_ne_top _) (finite_event _ _)),sum_div]
  apply sum_congr rfl
  intro ω hw
  rw [ENNReal.toReal_mul,show μ ω=(worlds.card:ℝ≥0∞)⁻¹ from PMF.uniformOfFinset_apply_of_mem nonempty hw]
  dsimp only [ν]
  rw [PMF.toOuterMeasure_map_apply,coin_event]
  simp [div_eq_mul_inv,mul_comm]

def testPrices (s : InnerSeries n k cap W) (hW : 0<W) (τ : ℝ) (T : ℕ → ℕ) (i : ℕ) :=
  let a:=s.data hW i
  let m:=4*τ/W
  let kPrice:=1/τ
  priceIterates a.view a.wr W (1/(m+kPrice*s.degree i)) m kPrice (T (s.degree i))

/-- The only graph identification needed for a single test is that each
returned suffix edge has been placed in its assigned box, with the same
public edge and endpoint predicates used by the sampling lemma. -/
theorem routed_rank (s : InnerSeries n k cap W) (hW : 0<W) (τ r : ℝ) (T : ℕ → ℕ)
    (i : ℕ) (p : Test W τ) (j : Fin k) (J ret : Finset (Edge n)) (F : Finset (Fin n)) (loss : ℚ)
    (edgeRule : J=(s.J i).filter (fun e=>publicTest (s.data hW i) τ p e))
    (vertexRule : F=boolSet (vertexTest (s.data hW i) τ p (testPrices s hW τ T i)))
    (inside : ret⊆UnknownLength.edgeSet (s.eligibleSlot hW τ i p j))
    (budget : (loss:ℝ)≤((1/33:ℝ)*(s.data hW i).mu τ/4)*r)
    (hit : (benchmark J F:ℚ)/33-loss<optimumWeight (internalEdges ret F) (fun _=>1)) :
    slotRank s hW τ (1/33) r T i p j := by
  subst J F
  let f:=vertexTest (s.data hW i) τ p (testPrices s hW τ T i)
  let J:=(s.J i).filter (fun e=>publicTest (s.data hW i) τ p e)
  let Y:=UnknownLength.edgeSet (s.eligibleSlot hW τ i p j)
  have sub : keepVertices ret f⊆keepVertices Y f := filter_subset_filter _ inside
  have optSub : optimumWeight (keepVertices ret f) (fun _=>1)≤optimumWeight (keepVertices Y f) (fun _=>1) :=
    (optimumMatching_spec _ _).2 _ ⟨((optimumMatching_spec _ _).1.1).trans sub,(optimumMatching_spec _ _).1.2⟩
  have benchmarkEq : (benchmark J (boolSet f):ℚ)=optimumWeight (keepVertices J f) (fun _=>1) := by
    simp [benchmark,optimumWeight,unitWeight,internal_keep]
  change (benchmark J (boolSet f):ℚ)/33-loss<optimumWeight (internalEdges ret (boolSet f)) (fun _=>1) at hit
  rw [benchmarkEq,internal_keep] at hit
  have fine:=(Rat.cast_lt (K:=ℝ)).2 (hit.trans_le optSub)
  push_cast at fine
  change (1/33:ℝ)*(optimumWeight (keepVertices J f) (fun _=>1):ℝ)≤(optimumWeight (keepVertices Y f) (fun _=>1):ℝ)+_
  linarith only [fine,budget]

end MatchingPTAS.CausalCall
