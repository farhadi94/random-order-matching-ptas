import MatchingPTAS.FullStage

/-! Charging the discrepancy between the full estimator and the capped
graph to the two actual degree moments. Both moments apply before the new
intervals are exposed, so this bound holds for every observation. -/
namespace MatchingPTAS.Concentration
open Finset LocalPatterns EndpointSample

theorem small_set_weight (S : Finset (Fin n)) (w : Fin n → ℝ) {p U V : ℝ}
    (hp : 1≤p) (card : (S.card:ℝ)*p^2≤U) (sq : ∑ v,(w v-1)^2≤V) :
    (∑ v∈S,w v)*p ≤ (3*U+V)/2 := by
  have pp : 0<p := by linarith
  have elem (v : Fin n) : 2*p*w v ≤ 2*p+p^2+(w v-1)^2 := by
    nlinarith only [sq_nonneg (p-(w v-1))]
  have agg := Finset.sum_le_sum (s:=S) (fun v _ => elem v)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at agg
  have subs := (Finset.sum_le_univ_sum_of_nonneg (s:=S) (fun v => sq_nonneg (w v-1))).trans sq
  have np := Nat.cast_nonneg (α:=ℝ) S.card
  have le : p≤p^2 := by nlinarith [mul_nonneg pp.le (sub_nonneg.mpr hp)]
  have use := mul_le_mul_of_nonneg_left le np
  nlinarith only [agg,subs,card,use]

theorem stage_exceptional_mass (edge : Fin m → Edge n) (z : Fin m → Bool) (J : Finset (Edge n))
    (Y : Finset (Fin n)) (R M N k : ℕ) (hM : 0<M) (hN : 0<N)
    (capped : ∀ v,(neighbors (crop J Y) v).card ≤ N)
    (w : Fin n → ℝ) {r C E : ℝ}
    (heavy : (∑ v∈Y,((incident J v).card:ℝ))*(N:ℝ)^(2*k)≤r)
    (moment : (∑ v∈active edge z, ((1+2*(incidentLabels edge v).card:ℕ):ℝ)^(R+M*(2*k+1)))≤C*r)
    (sq : ∑ v,(w v-1)^2≤E*r) :
    let H := remaining edge z
    let X := highVertices H (dyadicCutoff M N)
    (∑ v∈cropExceptions H J X Y R,w v)*(N:ℝ)^k ≤ ((3*(2+2^(M*(2*k+1))*C)+E)/2)*r := by
  intro H X
  let S := cropExceptions H J X Y R
  have count := crop_budget edge z J R M N (2*k) hM hN Y capped
  let Z := ∑ v∈active edge z,(1+2*(incidentLabels edge v).card)^(R+M*(2*k+1))
  have count' : (S.card:ℝ)*(N:ℝ)^(2*k) ≤
      2*(∑ v∈Y,((incident J v).card:ℝ))*(N:ℝ)^(2*k)+(2:ℝ)^(M*(2*k+1))*(Z:ℝ) := by exact_mod_cast count
  have zm : (Z:ℝ)≤C*r := by dsimp [Z]; push_cast; simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using moment
  have power : (N:ℝ)^(2*k)=((N:ℝ)^k)^2 := by rw [Nat.mul_comm,pow_mul]
  have size : (S.card:ℝ)*((N:ℝ)^k)^2 ≤ (2+2^(M*(2*k+1))*C)*r := by
    rw [← power]
    nlinarith only [count',heavy,mul_le_mul_of_nonneg_left zm (show 0≤(2:ℝ)^(M*(2*k+1)) by positivity)]
  have ppos : 1≤(N:ℝ)^k := one_le_pow₀ (by exact_mod_cast (show 1≤N by omega))
  have bound := small_set_weight S w ppos size sq
  exact bound.trans_eq (by ring)

end MatchingPTAS.Concentration
