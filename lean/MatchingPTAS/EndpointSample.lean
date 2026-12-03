import MatchingPTAS.SamplingEventCount
import MatchingPTAS.SmallMatching

/-! Sampling edges and deleting their endpoints. The theorem is conditional on any
fixed reference graph, presented as an indexed edge list. Repeated entries are allowed
in these counting lemmas, although the streaming application has distinct edges. -/
noncomputable section
namespace MatchingPTAS.EndpointSample
open Finset Concentration
open scoped NNReal

variable {n m : ℕ}

def sampleCoin (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ((cond b p (1-p) : ℝ≥0) : ENNReal)) (by simp [hp])

def incidentLabels (edge : Fin m → Edge n) (v : Fin n) : Finset (Fin m) := by
  classical exact univ.filter (fun i => (edge i).Incident v)

def survives (edge : Fin m → Edge n) (v : Fin n) (z : Fin m → Bool) : Bool :=
  decide (∀ i ∈ incidentLabels edge v, z i = false)

theorem survival_probability (edge : Fin m → Edge n) (v : Fin n) (p : ℝ≥0) (hp : p ≤ 1) :
    productMean (fun _ : Fin m => sampleCoin p hp)
      (fun z => if survives edge v z then 1 else 0) =
    (1-(p : ℝ))^(incidentLabels edge v).card := by
  classical
  let s := incidentLabels edge v
  let g := fun (i : Fin m) (b : Bool) => if i ∈ s → b = false then (1:ℝ) else 0
  have eq (z : Fin m → Bool) : (if survives edge v z then (1:ℝ) else 0) = ∏ i, g i (z i) := by
    rw [show (∏ i, g i (z i)) = _ from Fintype.prod_boole (M₀ := ℝ) (p := fun i => i ∈ s → z i = false)]
    simp [survives,s]
  simp_rw [eq]
  rw [product_test]
  have coord (i : Fin m) : oneMean (sampleCoin p hp) (g i) =
      if i ∈ s then 1-(p:ℝ) else 1 := by
    by_cases h : i ∈ s <;> simp [oneMean,g,h,sampleCoin,PMF.ofFintype_apply, NNReal.coe_sub hp]
  simp_rw [coord]
  rw [← Finset.prod_filter]
  simp [s]

/-- Resampling one edge can change the survival of only its two endpoints. -/
theorem changed_vertices (edge : Fin m → Edge n) (j : Fin m) (x y : Fin m → Bool)
    (h : ∀ l, l ≠ j → x l = y l) :
    (univ.filter (fun v => survives edge v x ≠ survives edge v y)).card ≤ 2 := by
  classical
  apply (Finset.card_le_card (t := {(edge j).lo,(edge j).hi}) _).trans Finset.card_le_two
  intro v hv
  by_contra hnot
  have hn : j ∉ incidentLabels edge v := by
    intro hj
    have hh : v = (edge j).lo ∨ v = (edge j).hi := (Finset.mem_filter.mp hj).2
    exact hnot (by simpa using hh)
  have iff : (∀ i ∈ incidentLabels edge v, x i = false) ↔
      (∀ i ∈ incidentLabels edge v, y i = false) := by
    constructor <;> intro h0 i hi <;> have hxy := h i (fun he => hn (he ▸ hi))
    · simpa only [← hxy] using h0 i hi
    · simpa only [hxy] using h0 i hi
  exact (Finset.mem_filter.mp hv).2 (by simp only [survives, propext iff])

/-- Bounded differences for the total weight of surviving vertices. Weights may depend
on the original degrees and may vanish outside a chosen degree range. -/
theorem survival_weight_tail (edge : Fin m → Edge n) (p : ℝ≥0) (hp : p ≤ 1)
    (w : Fin n → ℝ) (W t : ℝ) (hm : 0 < m) (hW : 0 < W) (ht : 0 ≤ t)
    (hw : ∀ v, 0 ≤ w v ∧ w v ≤ W) :
    productMean (fun _ : Fin m => sampleCoin p hp) (fun z =>
      if (∑ v, w v*(1-(p:ℝ))^(incidentLabels edge v).card) + t ≤
        eventWeight w (survives edge) z then 1 else 0) ≤
      Real.exp (-2*t^2/(m*(2*W)^2)) := by
  have hV : 0 < ∑ _j : Fin m, (((2 : ℕ) : ℝ)*W)^2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    positivity
  have bound := exceptional_weight_tail (fun _ : Fin m => sampleCoin p hp) w (survives edge)
    W hW.le hw (fun _ => 2) (changed_vertices edge)
    (fun v => (1-(p:ℝ))^(incidentLabels edge v).card)
    (fun v => (survival_probability edge v p hp).le) t ht hV
  simpa using bound

end MatchingPTAS.EndpointSample
