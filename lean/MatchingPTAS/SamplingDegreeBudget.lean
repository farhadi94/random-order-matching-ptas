import MatchingPTAS.SamplingDegreeInduction

/-! # Rank-scale budgets for a degree-test step

The high vertices have small total charge even if their identities correlate arbitrarily
with the reference graph. A fixed vertex cover controls the next edge count after the
large-degree mass has been bounded.
-/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}

theorem degree_sum_le (l r : Fin m → V) : (∑ v, (incidentEdges l r v).card) ≤ 2*m := by
  classical
  have hd (v : V) : (incidentEdges l r v).card = ∑ e, if l e = v ∨ r e = v then 1 else 0 := by simp [incidentEdges]
  simp_rw [hd]; rw [Finset.sum_comm]
  calc
    _ ≤ ∑ e : Fin m, ∑ v : V, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0)) := by
      apply Finset.sum_le_sum; intro e _; apply Finset.sum_le_sum; intro v _
      by_cases hl : l e = v <;> by_cases hr : r e = v <;> simp [hl, hr]
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]

/-- A uniform deterministic bound for the total weight on vertices of degree at least
`d`, using only the global quadratic deviation of the weights and the edge count. -/
theorem weight_on_high_degrees (l r : Fin m → V) (G : Finset V) (d : ℝ) (hd : 0 < d)
    (hG : ∀ v ∈ G, d ≤ (incidentEdges l r v).card) (w : V → ℝ) :
    ∑ v ∈ G, w v ≤ 4*m/d + ∑ v, (w v-1)^2 := by
  have h1 : (G.card:ℝ)*d ≤ ∑ v ∈ G, ((incidentEdges l r v).card:ℝ) := by
    simpa using Finset.sum_le_sum (s := G) (fun v hv => hG v hv)
  have h2 : (∑ v ∈ G, ((incidentEdges l r v).card:ℝ)) ≤ ∑ v, ((incidentEdges l r v).card:ℝ) :=
    Finset.sum_le_univ_sum_of_nonneg (fun v => Nat.cast_nonneg _)
  have h3 : (∑ v, ((incidentEdges l r v).card:ℝ)) ≤ 2*m := by exact_mod_cast degree_sum_le l r
  have hc : (G.card:ℝ) ≤ 2*m/d := (le_div_iff₀ hd).mpr (h1.trans (h2.trans h3))
  have hs := Finset.sum_le_sum (s := G) (fun v _ => (show w v ≤ 2+(w v-1)^2 by nlinarith [sq_nonneg (w v-3/2)]))
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  have h4 : (∑ v ∈ G, (w v-1)^2) ≤ ∑ v, (w v-1)^2 := Finset.sum_le_univ_sum_of_nonneg (fun v => sq_nonneg _)
  rw [show 4*(m:ℝ)/d = 2*(2*(m:ℝ)/d) by ring]; linarith

/-- Exact physical labels still available after counting third-interval arrivals and
removing failed vertices. -/
def remainingLabels (l r : Fin m → V) (t : ℝ) (z : Fin m → Option Bool) : Finset (Fin m) :=
  univ.filter (fun e => z e ≠ some false ∧ sampledDegree (incidentEdges l r (l e)) z ≤ t ∧
    sampledDegree (incidentEdges l r (r e)) z ≤ t)

/-- The next graph has at most `|Z|d` ordinary incidence and the aggregate charge of
its vertices above degree `d`. The fixed original cover also covers every remaining edge. -/
theorem next_edge_count (l r : Fin m → V) (Z : Finset V) (cover : ∀ e, l e ∈ Z ∨ r e ∈ Z)
    (w : V → ℝ) (hw : ∀ v, 1 ≤ w v) (z : Fin m → Option Bool) (t d : ℝ) (hd : 0 ≤ d) :
    ((remainingLabels l r t z).card:ℝ) ≤ (Z.card:ℝ)*d + nextHeavy l r w t d z := by
  classical
  have hsub : remainingLabels l r t z ⊆ Z.biUnion (nextIncident l r t z) := by
    intro e he; have h := (Finset.mem_filter.mp he).2
    rcases cover e with hl | hr
    · exact Finset.mem_biUnion.mpr ⟨l e, hl, Finset.mem_filter.mpr ⟨by simp [incidentEdges], h⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨r e, hr, Finset.mem_filter.mpr ⟨by simp [incidentEdges], h⟩⟩
  have hs : ((remainingLabels l r t z).card:ℝ) ≤ ∑ v ∈ Z, ((nextIncident l r t z v).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  let k (v : V) : ℝ := (nextIncident l r t z v).card
  let heavy (v : V) : ℝ := if d < k v then w v * k v else 0
  have hh (v : V) : k v ≤ d + heavy v := by
    unfold heavy; by_cases hk : d < k v
    · rw [if_pos hk]; have h := mul_le_mul_of_nonneg_right (hw v) (by dsimp [k]; positivity : 0 ≤ k v); linarith
    · simp [hk, le_of_not_gt hk]
  have H := Finset.sum_le_sum (s := Z) (fun v _ => hh v)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at H
  have hnon (v : V) : 0 ≤ heavy v := by unfold heavy; split <;> first | apply mul_nonneg (by linarith [hw v]) (by dsimp [k]; positivity) | exact le_rfl
  exact hs.trans (H.trans (add_le_add_right (Finset.sum_le_univ_sum_of_nonneg hnon) _))

private theorem exp_decay_degree (a d k : ℝ) (ha : 0 < a) (hk : d ≤ k) :
    k * Real.exp (-a*k) ≤ (2/a) * Real.exp (-a*d/2) := by
  have hfactor : k ≤ (2/a) * Real.exp (a*k/2) := by
    field_simp [ha]; nlinarith [Real.add_one_le_exp (k*a/2)]
  calc
    _ ≤ ((2/a)*Real.exp (a*k/2))*Real.exp (-a*k) := mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _)
    _ = (2/a)*Real.exp (-a*k/2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hk)])) (by positivity)

/-- Closed numerical bound for a degree scale. The centering term depends only on
edge count and the global quadratic moment of the vertex weights. The cutoff `K`
does not enter this term. It enters the separate hub probability and the bounded
differences cost through the maximum medium-degree charge `C*K`. -/
theorem next_heavy_explicit (l r : Fin m → V) (w : V → ℝ) (C : ℝ) (hC : 0 < C)
    (hw : ∀ v, 0 ≤ w v ∧ w v ≤ C) (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1)
    (D d K : ℝ) (hD : 0 < D) (hd : 3*D/4 ≤ d) (hK : d ≤ K)
    (hm : 0 < m) (u : ℝ) (hu : 0 ≤ u) :
    productMean (fun _ : Fin m => phaseLaw 0 q le_rfl hq.le (by simpa using hq'))
      (fun z => if (9/(q:ℝ)^2)*Real.exp (-(q:ℝ)^2*d/9)*(4*m/d + ∑ v, (w v-1)^2) + u ≤
        nextHeavy l r w ((q:ℝ)*D/2) d z then 1 else 0) ≤
      Real.exp (-u^2/(2*m*(C*K)^2)) + (Fintype.card V : ℝ) * Real.exp (-(2/9:ℝ)*(q:ℝ)^2*K) := by
  let G := mediumDegree l r d K
  let a := (2/9:ℝ)*(q:ℝ)^2
  let L := (2/a) * Real.exp (-a*d/2)
  have qpos : (0:ℝ) < q := by exact_mod_cast hq
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hdpos : 0 < d := by linarith
  have pred (v : V) (h : v ∈ G) : d < (incidentEdges l r v).card ∧ ((incidentEdges l r v).card:ℝ) ≤ K := (Finset.mem_filter.mp h).2
  have cap (v : V) (h : v ∈ G) : w v * (incidentEdges l r v).card ≤ C*K :=
    mul_le_mul (hw v).2 (pred v h).2 (Nat.cast_nonneg _) hC.le
  have H := next_heavy_tail l r w (fun v => (hw v).1) q hq.le hq' D d K hD hd hK (C*K)
    (mul_pos hC (hdpos.trans_le hK)) cap hm u hu
  have center : (∑ v ∈ G, w v*(incidentEdges l r v).card*Real.exp (-a*(incidentEdges l r v).card)) ≤
      L*(4*m/d+∑ v, (w v-1)^2) := by
    calc
      _ ≤ ∑ v ∈ G, L*w v := by
        apply Finset.sum_le_sum; intro v hv; rw [mul_assoc, mul_comm L]
        exact mul_le_mul_of_nonneg_left (exp_decay_degree a d _ ha (pred v hv).1.le) (hw v).1
      _ = L * ∑ v ∈ G, w v := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (weight_on_high_degrees l r G d hdpos (fun v hv => (pred v hv).1.le) w) hL
  have heq : L = (9/(q:ℝ)^2)*Real.exp (-(q:ℝ)^2*d/9) := by
    dsimp [L, a]; congr 1
    · field_simp
    · congr 1; ring
  rw [heq] at center
  apply le_trans _ H; apply product_mono; intro z
  have hqalg : ∀ k : ℝ, -a*k = -(2/9:ℝ)*(q:ℝ)^2*k := by intro k; dsimp [a]; ring
  simp_rw [hqalg] at center
  change (∑ v ∈ mediumDegree l r d K, _) ≤ _ at center
  split_ifs <;> linarith

end MatchingPTAS.Concentration
