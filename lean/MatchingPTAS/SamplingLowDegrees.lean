import MatchingPTAS.SamplingDegree

/-! # False removals at the low end of the degree test -/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset Real
variable {m : ℕ}

/-- A positive degree at most `D/4` is incorrectly removed with probability at most
`exp (−q²D/2)`, even though the degree tests at different vertices may share an edge. -/
theorem low_degree_removed (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (s : Finset (Fin m))
    (D : ℝ) (hD : 0 < D) (hk : 0 < s.card) (hl : (s.card:ℝ) ≤ D/4) :
    productMean (fun _ : Fin m => phaseLaw 0 q le_rfl hq (by simpa using hq'))
      (fun z => if (q:ℝ)*D/2 < sampledDegree s z then 1 else 0) ≤ exp (-(q:ℝ)^2*D/2) := by
  classical
  let μ := phaseLaw 0 q le_rfl hq (by simpa using hq')
  have hs : (∑ e : Fin m, (if e ∈ s then (1:ℝ) else 0)^2) = s.card := by
    simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)]; simp
  have qpos : (0:ℝ) ≤ q := by exact_mod_cast hq
  have gap : 0 ≤ (q:ℝ)*D/2 - (q:ℝ)*s.card := by
    nlinarith [mul_nonneg qpos (by linarith : 0 ≤ D/2-(s.card:ℝ))]
  have H := bounded_differences_upper (fun _ : Fin m => μ) (sampledDegree s) _ (fun i => by split <;> norm_num)
    (sampledDegree_differences s) ((q:ℝ)*D/2 - (q:ℝ)*s.card) gap (by rw [hs]; exact_mod_cast hk)
  rw [hs, sampledDegree_mean q hq hq' s] at H
  apply (le_trans _ H).trans
  · apply exp_le_exp.mpr; apply (div_le_iff₀ (by exact_mod_cast hk : 0 < (s.card:ℝ))).mpr
    have hp := mul_nonneg (sq_nonneg (q:ℝ)) (mul_nonneg (by linarith : 0 ≤ D-4*s.card) (by linarith : 0 ≤ D-s.card))
    nlinarith
  · apply product_mono; intro z; split_ifs <;> linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The total number of erroneous removals from any fixed positive low-degree class.
The bound exposes dependence on the actual number of physical labels `m`. -/
theorem low_degree_removal_count (l r : Fin m → V) (G : Finset V) (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (D : ℝ) (hD : 0 < D) (hG : ∀ v ∈ G, 0 < (incidentEdges l r v).card ∧ ((incidentEdges l r v).card:ℝ) ≤ D/4)
    (hm : 0 < m) (u : ℝ) (hu : 0 ≤ u) :
    productMean (fun _ : Fin m => phaseLaw 0 q le_rfl hq (by simpa using hq'))
      (fun z => if G.card*exp (-(q:ℝ)^2*D/2)+u ≤
        ((G.filter fun v => (q:ℝ)*D/2 < sampledDegree (incidentEdges l r v) z).card:ℝ) then 1 else 0) ≤
      exp (-u^2/(2*m)) := by
  classical
  let t := (q:ℝ)*D/2
  let flag (v : V) (z : Fin m → Option Bool) := decide (v ∈ G ∧ t < sampledDegree (incidentEdges l r v) z)
  let ρ (v : V) := if v ∈ G then exp (-(q:ℝ)^2*D/2) else 0
  let μ := phaseLaw 0 q le_rfl hq (by simpa using hq')
  have prob (v : V) : productMean (fun _ : Fin m => μ) (fun z => if flag v z then 1 else 0) ≤ ρ v := by
    by_cases hv : v ∈ G
    · simpa [flag, hv, ρ, μ, t] using low_degree_removed q hq hq' (incidentEdges l r v) D hD (hG v hv).1 (hG v hv).2
    · simp [flag, hv, ρ, productMean_explicit]
  have inv (v : V) (z : Fin m → Option Bool) : (flag v z : Prop) ↔ v ∈ G ∧ ¬(survivesIn l r G t v z : Prop) := by
    by_cases hv : v ∈ G <;> simp [flag, survivesIn, hv]
  have loc (e : Fin m) (z y : Fin m → Option Bool) (h : ∀ i, i ≠ e → z i = y i) :
      (univ.filter (fun v => flag v z ≠ flag v y)).card ≤ 2 := by
    apply le_trans _ (survival_local l r G t e z y h)
    apply Finset.card_le_card; intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro ha; apply hv; exact Bool.eq_iff_iff.mpr (by rw [inv, inv, ha])
  have hV : (0:ℝ) < ∑ _ : Fin m, ((2:ℕ)*(1:ℝ))^2 := by simp; positivity
  have H := exceptional_weight_tail (fun _ : Fin m => μ) (fun _ => 1) flag 1 (by norm_num) (fun _ => by norm_num)
    (fun _ => 2) loc ρ prob u hu hV
  have hr : (∑ v, 1 * ρ v) = G.card*exp (-(q:ℝ)^2*D/2) := by simp [ρ]
  have hwt (z) : eventWeight (fun _ => 1) flag z = ((G.filter fun v => t < sampledDegree (incidentEdges l r v) z).card:ℝ) := by
    simp [eventWeight, flag, Finset.filter_and]; congr 1; ext v; simp
  rw [hr] at H; simp_rw [hwt] at H; convert H using 2; simp; ring

end MatchingPTAS.Concentration
