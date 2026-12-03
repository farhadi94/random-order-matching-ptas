import MatchingPTAS.CensoredGraph
import MatchingPTAS.EndpointDegrees
import Mathlib.Analysis.Complex.Exponential

/-! An explicit concentration bound for squared local ball sizes after deleting
the endpoints of sampled reference edges. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open Finset Concentration LocalPatterns
open scoped NNReal

variable {n m : ℕ}

private def moment (s k : ℕ) : ℝ := if k = 0 then 0 else (1+2*(k : ℝ))^s

theorem degree_moment_uniform {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (s k : ℕ) :
    moment s k*(1-p)^k ≤ (2/p)^s*s.factorial*Real.exp p := by
  have pos : 0 < (2/p)^s := pow_pos (by positivity) _
  by_cases hk : k = 0
  · simp [moment,hk]
    positivity
  · rw [moment, if_neg hk]
    have hbase : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have htail : (1-p)^k ≤ Real.exp (-p*k) := by
      rw [mul_comm (-p), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) hbase k
    let x := p*((k : ℝ)+1)
    have hcoef : 1+2*(k:ℝ) ≤ (2/p)*x := by dsimp [x]; field_simp; linarith
    have hpow := Real.pow_div_factorial_le_exp x (by dsimp [x]; positivity) s
    have hfac : 0 < (s.factorial : ℝ) := by positivity
    have hx : x^s ≤ Real.exp x*s.factorial := (div_le_iff₀ hfac).mp hpow
    calc
      _ ≤ ((2/p)*x)^s*Real.exp (-p*k) := mul_le_mul
        (pow_le_pow_left₀ (by positivity) hcoef s) htail
        (pow_nonneg (by linarith) _) (by dsimp [x]; positivity)
      _ ≤ (2/p)^s*(Real.exp x*s.factorial)*Real.exp (-p*k) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx pos.le) (Real.exp_pos _).le
      _ = _ := by
        have eq : Real.exp x * Real.exp (-p*k) = Real.exp p := by
          rw [← Real.exp_add]; dsimp [x]; congr 1; ring
        calc
          _ = (2/p)^s*s.factorial*(Real.exp x * Real.exp (-p*k)) := by ring
          _ = _ := by rw [eq]

private theorem degree_pos_iff (e : Fin m → Edge n) (v : Fin n) :
    (incidentLabels e v).card ≠ 0 ↔ v ∈ coveredVertices (univ.image e) := by
  classical
  rw [← Nat.pos_iff_ne_zero, Finset.card_pos, mem_coveredVertices]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,Finset.mem_image_of_mem _ (Finset.mem_univ i), (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨f,hf,fv⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fv⟩⟩

private theorem sum_moments (e : Fin m → Edge n) (z : Fin m → Bool) (s : ℕ) :
    (∑ v ∈ active e z, ((1+2*(incidentLabels e v).card : ℕ) : ℝ)^s) =
      eventWeight (fun v => moment s (incidentLabels e v).card) (survives e) z := by
  classical
  let val := fun v => (((1+2*(incidentLabels e v).card : ℕ) : ℝ)^s)
  calc
    _ = ∑ v, if v ∈ active e z then val v else 0 := by simp [val]
    _ = _ := by
      unfold eventWeight
      apply Finset.sum_congr rfl
      intro v _
      by_cases hd : (incidentLabels e v).card = 0
      · have hn : v ∉ coveredVertices (univ.image e) := fun h => (degree_pos_iff e v).mpr h hd
        simp [active, hn, moment, hd]
      · have hc := (degree_pos_iff e v).mp hd
        cases hv : survives e v z <;> simp [active,hc,hv,moment,hd,val]

/-- The same surviving degree moment controls all cutoffs used later in a run. -/
theorem surviving_moment_tail (e : Fin m → Edge n) (p : ℝ≥0) (hp : 0 < p) (hp' : p ≤ 1)
    (s K : ℕ) (t : ℝ) (hm : 0 < m) (ht : 0 ≤ t) :
    let C := (2/(p:ℝ))^s*s.factorial*Real.exp p
    let W := (1+2*(K:ℝ))^s
    productMean (fun _ : Fin m => sampleCoin p hp') (fun z =>
      if 2*m*C+t ≤ ∑ v ∈ active e z, ((1+2*(incidentLabels e v).card : ℕ) : ℝ)^s then 1 else 0) ≤
      Real.exp (-2*t^2/(m*(2*W)^2)) + n*(1-(p:ℝ))^(K+1) := by
  intro C W
  simp_rw [sum_moments]
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  have hpR' : (p:ℝ) ≤ 1 := by exact_mod_cast hp'
  apply degree_moment_tail e p hp' (moment s) K C W t hm (by dsimp [W]; positivity) ht
    (by dsimp [C]; positivity)
  · intro k; unfold moment; split <;> positivity
  · simp [moment]
  · intro k hk; unfold moment; split
    · dsimp [W]; positivity
    · apply pow_le_pow_left₀ (by positivity)
      have := (Nat.cast_le (α := ℝ)).mpr hk
      linarith
  · intro k _
    exact degree_moment_uniform hpR hpR' _ _

/-- Squared nontrivial ball sizes are controlled by an original-degree moment
with an explicit hub and bounded-differences failure probability. -/
theorem squared_ball_tail (e : Fin m → Edge n) (p : ℝ≥0) (hp : 0 < p) (hp' : p ≤ 1)
    (r K : ℕ) (t : ℝ) (hm : 0 < m) (ht : 0 ≤ t) :
    let s := r+2*r
    let C := (2/(p:ℝ))^s*s.factorial*Real.exp p
    let W := (1+2*(K:ℝ))^s
    productMean (fun _ : Fin m => sampleCoin p hp') (fun z =>
      if 2*m*C+t ≤ ((∑ v, ((ball (remaining e z) v r).card-1)^2 : ℕ) : ℝ)
      then 1 else 0) ≤ Real.exp (-2*t^2/(m*(2*W)^2)) + n*(1-(p:ℝ))^(K+1) := by
  let s := r+2*r
  let C := (2/(p:ℝ))^s*s.factorial*Real.exp p
  let W := (1+2*(K:ℝ))^s
  change _ ≤ Real.exp (-2*t^2/(m*(2*W)^2)) + _
  apply le_trans _ (surviving_moment_tail e p hp hp' s K t hm ht)
  apply product_mono
  intro z
  have hs :
      ((∑ v, ((ball (remaining e z) v r).card-1)^2 : ℕ) : ℝ) ≤
      ∑ v ∈ active e z, ((1+2*(incidentLabels e v).card : ℕ) : ℝ)^s := by
    exact_mod_cast squared_balls e z r
  split_ifs <;> norm_num
  linarith

end MatchingPTAS.EndpointSample
