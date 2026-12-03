import MatchingPTAS.CensorPrefixLoss
import MatchingPTAS.EligibilityFreshCut
import MatchingPTAS.ReferenceSample

/-! Parameters for thinning a rank-linear archive. The rate and cutoff
are chosen from its preceding size bound and the requested vertex loss. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset EndpointSample EligibilityStability Concentration
open scoped NNReal Classical

structure TrimTuning where
  rate : ℚ
  degree : ℕ

def TrimTuning.ok (t : TrimTuning) (F tol time : ℝ) : Prop :=
  0<t.rate ∧ t.rate≤1 ∧ (t.rate:ℝ)≤time ∧
    4*(t.rate:ℝ)*F≤tol/4 ∧ 2*F≤(t.degree+1:ℝ)*(tol/4)

theorem choose_trim {F tol time : ℝ} (size : 0<F) (loss : 0<tol) (duration : 0<time) :
    ∃t : TrimTuning,t.ok F tol time := by
  let bound := min time (min 1 (tol/(16*F)))
  have pos : 0<bound := lt_min duration (lt_min zero_lt_one (by positivity))
  obtain ⟨p,hp,small⟩ := exists_rat_btwn pos
  have room := (lt_min_iff.mp small).2
  let d := ⌈8*F/tol⌉₊
  have cutoff := (div_le_iff₀ loss).mp (Nat.le_ceil (8*F/tol))
  refine ⟨⟨p,d⟩,by exact_mod_cast hp,by exact_mod_cast (lt_min_iff.mp room).1.le,
    (lt_min_iff.mp small).1.le,?_,?_⟩
  · have h := (lt_div_iff₀ (by positivity : 0<16*F)).mp (lt_min_iff.mp room).2
    dsimp;nlinarith only [h]
  · change 2*F≤((d:ℝ)+1)*(tol/4)
    dsimp [d];nlinarith only [cutoff,loss]

theorem TrimTuning.conditional_loss (a : TrimTuning) (F tol time : ℝ) (ok : a.ok F tol time)
    {n m : ℕ} (e : Fin m→Edge n) (r : ℝ) (ℓ : ℕ) (rank : 16*(ℓ:ℝ)≤tol*r)
    (size : (m:ℝ)≤F*r) (nonneg : 0≤r) :
    let p : ℝ≥0 := ⟨(a.rate:ℝ),by exact_mod_cast ok.1.le⟩
    let hp : p≤1 := by change (a.rate:ℝ)≤1;exact_mod_cast ok.2.1
    let B := univ.image e
    let D := fun z : Fin m→Bool => (univ.filter (fun i => z i)).image e
    productMean (fun _ => sampleCoin p hp) (fun z =>
      if tol*r<((removed B (D z) a.degree).card:ℝ) then 1 else 0)≤Real.exp (-(ℓ:ℝ)) := by
  intro p hp B D
  let L := ⌈2*(m:ℝ)*p+2*ℓ⌉₊
  have tail := fixed_censor_loss p hp (univ : Finset (Fin m)) L (2*ℓ) (by simp [L,Nat.le_ceil])
  apply le_trans _ (tail.trans_eq (by congr 1;ring))
  apply product_mono
  intro z
  by_cases hit : L≤(univ.filter (fun i => z i)).card
  · rw [if_pos hit];split <;> norm_num
  · rw [if_neg hit]
    have less := Nat.lt_ceil.mp (lt_of_not_ge hit)
    have raw := removed_card B (D z) a.degree
    have hc0 : (univ.image e).card ≤ (univ : Finset (Fin m)).card := card_image_le
    have hc : (B.card:ℝ)≤m := by simpa [B] using (Nat.cast_le (α:=ℝ)).mpr hc0
    have samples : ((D z).card:ℝ)≤(univ.filter (fun i => z i)).card := by exact_mod_cast card_image_le
    have bound : ((removed B (D z) a.degree).card:ℝ)≤2*(D z).card+(dense (PriceRound.clear (coveredVertices (D z)) B) a.degree).card := by exact_mod_cast raw.1
    have db : ((a.degree:ℝ)+1)*(dense (PriceRound.clear (coveredVertices (D z)) B) a.degree).card≤2*B.card := by exact_mod_cast raw.2
    have fine := mul_le_mul_of_nonneg_right ok.2.2.2.2 nonneg
    have denseBound : ((dense (PriceRound.clear (coveredVertices (D z)) B) a.degree).card:ℝ)≤tol/4*r := by
      apply (le_of_mul_le_mul_left (a:=((a.degree:ℝ)+1)) _ (by positivity))
      nlinarith only [db,hc,size,fine]
    have charge := mul_le_mul_of_nonneg_right ok.2.2.2.1 nonneg
    have mf' := mul_le_mul_of_nonneg_left size p.coe_nonneg
    change (4*(p:ℝ)*F)*r≤_ at charge
    have safe : ¬tol*r<((removed B (D z) a.degree).card:ℝ) := by
      change ((univ.filter (fun i => z i)).card:ℝ)<2*(m:ℝ)*p+2*ℓ at less
      nlinarith only [rank,less,samples,bound,denseBound,charge,mf']
    simp [safe]

end MatchingPTAS.CausalCall
