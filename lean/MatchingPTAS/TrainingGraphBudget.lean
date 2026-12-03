import MatchingPTAS.DegreeObservation
import MatchingPTAS.SamplingCropBudget
import MatchingPTAS.SmallMatching

/-! The edge and degree bounds used by the next stage share one invariant.
The cover is fixed on the original graph. Internal-edge filtering after
each load test costs no extra failure probability. -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns

structure GraphBudget (J : Finset (Edge n)) (w : Fin n → ℝ) (N j : ℕ) (r : ℝ) : Prop where
  size : (J.card:ℝ)≤3*r*N
  heavy : (∑ v∈highVertices J (N/2),w v*(incident J v).card)*(N:ℝ)^j≤r

theorem starting_budget {G P J : Finset (Edge n)} (feas : Feasible G P)
    (maximal : ∀ Q,Feasible G Q → Q.card≤P.card) (sub : J⊆G) (w : Fin n → ℝ)
    {N j : ℕ} (initial : 2*n≤N) :
    GraphBudget J w N j P.card := by
  classical
  constructor
  · have cnt : (J.card:ℝ)≤2*n*(P.card:ℝ) := by exact_mod_cast (Finset.card_le_card sub).trans (small_matching_buffer feas maximal)
    have big : (2:ℝ)*n≤N := by exact_mod_cast initial
    nlinarith only [cnt,mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α:=ℝ) P.card),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (Nat.cast_nonneg (α:=ℝ) P.card)]
  · have nil : highVertices J (N/2)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have same : incident J v = J.filter (fun e => v=e.lo ∨ v=e.hi) := by
        ext f
        constructor <;> intro hf <;> exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2⟩
      have deg : (incident J v).card≤n := by rw [same]; exact incident_edge_count J v
      have gt := (Finset.mem_filter.mp hv).2
      omega
    simp [nil]

theorem next_budget (e : Fin m ↪ Edge n) (z : Fin m → Option Bool) {w : Fin n → ℝ}
    (hw : ∀ v,1≤w v) (Z : Finset (Fin n)) (cover : ∀ i,(e i).lo∈Z ∨ (e i).hi∈Z)
    {t d r : ℝ} {N N' j : ℕ} (small : (Z.card:ℝ)≤2*r) (hd : 0≤d) (lower : d≤((N'/2:ℕ):ℝ))
    (Npos : 0<N') (step : N'≤N)
    (good : nextHeavy (fun i => (e i).lo) (fun i => (e i).hi) w t d z≤r/(N:ℝ)^j) :
    GraphBudget (physicalNext e z t) w N' j r := by
  classical
  let J := physicalNext e z t
  let XL := univ.filter (fun v => d<((incident J v).card:ℝ))
  let mass := ∑ v∈XL,w v*(incident J v).card
  have eq : mass=nextHeavy (fun i => (e i).lo) (fun i => (e i).hi) w t d z := high_charge_physical e z w t d
  have total := next_edge_count (fun i => (e i).lo) (fun i => (e i).hi) Z cover w hw z t d hd
  have count : (J.card:ℝ)≤Z.card*d+mass := by rw [eq];simpa only [J,remaining_map,Finset.card_map] using total
  have rp : 0≤r := by linarith only [small,Nat.cast_nonneg (α:=ℝ) Z.card]
  have np : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have n1 : 1≤(N':ℝ) := by exact_mod_cast Npos
  have powcap : 1≤(N:ℝ)^j := one_le_pow₀ np
  have nv : 0<(N:ℝ)^j := zero_lt_one.trans_le powcap
  have mc : mass*(N:ℝ)^j≤r := (le_div_iff₀ nv).mp (eq.trans_le good)
  have mp : 0≤mass := Finset.sum_nonneg (fun v _ => mul_nonneg (zero_le_one.trans (hw v)) (Nat.cast_nonneg _))
  have crude : mass≤r := (le_mul_of_one_le_right mp powcap).trans mc
  have boundD : d ≤ (N':ℝ) := lower.trans (by exact_mod_cast Nat.div_le_self N' 2)
  constructor
  · nlinarith only [count,crude,mul_le_mul_of_nonneg_right small hd,
      mul_le_mul_of_nonneg_left boundD rp,le_mul_of_one_le_right rp n1]
  · have inc : highVertices J (N'/2) ⊆ XL := by
      intro v hv
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,lower.trans_lt (by exact_mod_cast (Finset.mem_filter.mp hv).2)⟩
    have ss : (∑ v∈highVertices J (N'/2),w v*(incident J v).card)≤mass :=
      Finset.sum_le_sum_of_subset_of_nonneg inc (fun v _ _ => mul_nonneg (zero_le_one.trans (hw v)) (Nat.cast_nonneg _))
    exact (mul_le_mul ss (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast step) _) (by positivity) mp).trans mc

end MatchingPTAS.Concentration
