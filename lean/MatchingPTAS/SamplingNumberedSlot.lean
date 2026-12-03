import MatchingPTAS.SamplingConfidenceRescale
import MatchingPTAS.SamplingPhysicalOrder
import MatchingPTAS.CausalHashLaw
import MatchingPTAS.CausalKnownSuccess

/-! The failure event of a numbered price test under the complete
one-call distribution. The remainder of the physical trajectory may be
sampled by an arbitrary continuation after the column of hash bits. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset LoadTransfer SamplingDriver Sampling Acquisition Concentration EndpointSample Resources PriceRound Real
open scoped NNReal ENNReal Classical
variable {n m u v W O I D b cap : ℕ}

theorem choose_slot_rates (W : ℕ) (hW : 0<W) (τ time : ℝ) (hτ : 0<τ) (ht : 0<time) :
    ∃(κ q : ℚ), 0<κ ∧ κ≤1/16 ∧ 3*(κ:ℝ)≤(1/33:ℝ)*gridFraction W τ/4 ∧
       0<q ∧ q≤1 ∧ q≤κ/16 ∧ (q:ℝ)≤time := by
  have ct : (0:ℝ)<testCount W τ := by exact_mod_cast testCount_pos W τ
  have gain : 0<gridFraction W τ := by unfold gridFraction; positivity
  obtain ⟨κ,hk,hr⟩ := exists_rat_btwn (lt_min (by norm_num : (0:ℝ)<1/16)
    (show 0<gridFraction W τ/396 by positivity))
  obtain ⟨q,hq,qs⟩ := exists_rat_btwn (lt_min (show 0<(κ:ℝ)/16 by positivity) ht)
  have k16 : (κ:ℝ)<1/16 := hr.trans_le (min_le_left _ _)
  have cal := hr.trans_le (min_le_right _ _)
  have rare := qs.trans_le (min_le_left _ _)
  have small : (q:ℝ)≤1 := by linarith only [rare,k16]
  refine ⟨κ,q,by exact_mod_cast hk,?_,by linarith only [cal],by exact_mod_cast hq,by exact_mod_cast small,?_,(qs.trans_le (min_le_right _ _)).le⟩
  · exact Rat.cast_le.mp (by simpa using k16.le : (κ:ℝ)≤((1/16:ℚ):ℝ))
  · exact Rat.cast_le.mp (by simpa using rare.le : (q:ℝ)≤((κ/16:ℚ):ℝ))

private theorem event_le_one {α : Type*} (p : PMF α) (E : Set α) : (p.toOuterMeasure E).toReal≤1 := by
  have h : p.toOuterMeasure Set.univ=1 := (p.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)
  have le : p.toOuterMeasure E≤1 := (show p.toOuterMeasure E≤p.toOuterMeasure Set.univ from p.toOuterMeasure.mono (Set.subset_univ E)).trans_eq h
  simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞)≠⊤) le

def hashThen {α : Type*} (cfg : Config n) (N : ℕ) (d : Input n) (positive : ∀i,0≤cfg.size i)
    (next : (Edge n→Bool)→PMF α) (E : Set α) :=
  oneMean (coinLaw (arrivalBias cfg N d.training) (visible_rate_valid _ _ _ positive))
    (fun h=>((next h).toOuterMeasure E).toReal)

set_option maxHeartbeats 1200000 in
theorem numbered_suffix (cfg : Config n) (N : ℕ) (d : Input n) (positive : ∀i,0≤cfg.size i)
    (J : Finset (Edge n)) (F : Finset (Fin n)) (hard small r : ℕ) (γ : ℚ)
    (G : GraphInput n) (w : Edge n→ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W) (hW : 0<W)
    (P : Finset (Edge n)) (ε κ τ C ξ : ℝ) (T : ℕ→ℕ) (encode : Test W τ→Fin D) (o : Fin O) (i : Fin I) (p : Test W τ)
    (next : (Edge n→Bool)→PMF (SampledRun n (O*(I+1)*D) cap b G))
    (cal : 3*(γ:ℝ)≤(1/33:ℝ)*gridFraction W τ/4) (nonneg : 0≤γ)
    (route : ∀h (run : SampledRun n (O*(I+1)*D) cap b G),run∈(next h).support → run.stopped=false → (rawSelected d h).card<small →
      let s := SampledRun.series (O:=O) (I:=I) (D:=D) run w bounds o.val
      J=(s.J i.val).filter (fun e=>publicTest (s.data hW i.val) τ p e) ∧
      F=boolSet (vertexTest (s.data hW i.val) τ p (testPrices s hW τ T i.val)) ∧
      returned hard d h⊆UnknownLength.edgeSet (s.eligibleSlot hW τ i.val p (assigned o i.val I (encode p))) ∧
      (r:ℝ)≤run.scale) :
    let E := physicalFailure G w bounds P ε κ τ (1/33) C ξ hW T encode (.inr (.inr (.inr (o,i,p))))
    hashThen cfg N d positive next E≤suffixFailure cfg N d F hard small ((benchmark J F:ℚ)/33-3*γ*r) := by
  intro E
  let target := (benchmark J F:ℚ)/33-3*γ*r
  let bad (z : Edge n→Bool) : Prop := optimumWeight (internalEdges (returned hard d z) F) (fun _=>1)≤target ∨
    small≤(rawSelected d z).card ∨ small≤(returned hard d z).card
  let S (z : Edge n→Bool) : ℚ := if bad z then 1 else 0
  let μ:=coinLaw (arrivalBias cfg N d.training) (visible_rate_valid _ _ _ positive)
  change oneMean μ _≤(Sampling.mean _ S:ℝ)
  rw [←oneMean_coinLaw _ (visible_rate_valid cfg N d positive) S]
  apply Finset.sum_le_sum
  intro h _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  by_cases err : bad h
  · simpa [S,err] using event_le_one (next h) E
  · have trueRank : target<optimumWeight (internalEdges (returned hard d h) F) (fun _=>1) := lt_of_not_ge (fun h=>err (Or.inl h))
    have raw : (rawSelected d h).card<small := lt_of_not_ge (fun h=>err (Or.inr (Or.inl h)))
    have zero : (next h).toOuterMeasure E=0 := ((next h).toOuterMeasure_apply_eq_zero_iff _).mpr (by
      apply Set.disjoint_left.mpr
      intro run possible no
      change run.stopped=false ∧ ¬slotRank _ _ _ _ _ _ _ _ _ at no
      obtain ⟨edge,mask,inside,scale⟩ := route h run possible no.1 raw
      let s := SampledRun.series (O:=O) (I:=I) (D:=D) run w bounds o.val
      have mult : 0≤(1/33:ℝ)*gridFraction W τ/4 := (mul_nonneg (by norm_num) (by exact_mod_cast nonneg)).trans cal
      have budget : ((3*γ*r:ℚ):ℝ)≤(1/33:ℝ)*(s.data hW i.val).mu τ/4*run.scale := by
        change _≤(1/33:ℝ)*gridFraction W τ/4*run.scale
        push_cast
        exact mul_le_mul cal scale (Nat.cast_nonneg _) mult
      exact no.2 (routed_rank s hW τ run.scale T i.val p _ J _ F (3*γ*r) edge mask inside budget trueRank))
    simp [S,err,zero]

end MatchingPTAS.CausalCall
