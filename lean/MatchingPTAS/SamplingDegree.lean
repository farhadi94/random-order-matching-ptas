import MatchingPTAS.SamplingPatternTail
import MatchingPTAS.SamplingEventCount

/-! # The degree test in a training stage

After fixing the first two intervals and all removals, assign one independent
coordinate to each remaining original edge. Hitting the third interval has
conditional probability `q`. Remaining original weights and the active graph
are fixed throughout the statement.
-/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset Real
variable {m : ℕ}

def thirdHit (z : Option Bool) : ℝ := if z = some false then 1 else 0

def sampledDegree (s : Finset (Fin m)) (z : Fin m → Option Bool) : ℝ :=
  ∑ e ∈ s, thirdHit (z e)

/-- The exact mean and bounded differences of a sampled degree. Only its `s.card`
incident coordinates contribute to the variance proxy. -/
theorem sampledDegree_mean (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (s : Finset (Fin m)) :
    productMean (fun _ : Fin m => phaseLaw 0 q le_rfl hq (by simpa using hq')) (sampledDegree s) = (q:ℝ) * s.card := by
  classical
  let μ := phaseLaw 0 q le_rfl hq (by simpa using hq')
  have hs (e : Fin m) : productMean (fun _ : Fin m => μ) (fun z => thirdHit (z e)) = (q:ℝ) := by
    let f (z : Fin m → Option Bool) : ℚ := if Sampling.observed ∅ {e} z then 1 else 0
    have hv (z : Fin m → Option Bool) : (f z : ℝ) = thirdHit (z e) := by
      by_cases he : z e = some false <;> simp [f, Sampling.observed, thirdHit, he]
    have hl := phaseLaw_mean 0 q le_rfl hq (by simpa using hq') f
    simp_rw [hv] at hl
    have hb := Sampling.pattern_probability (E := Fin m) 0 q ∅ {e} (by simp)
    simpa [μ, f, hb] using hl
  induction s using Finset.induction_on with
  | empty => simp [sampledDegree, productMean_explicit]
  | @insert e s he ih =>
    have hin : sampledDegree (insert e s) = (fun z => thirdHit (z e) + sampledDegree s z) := by funext z; simp [sampledDegree, he]
    rw [hin, product_add (fun _ : Fin m => μ) (fun z => thirdHit (z e)) (sampledDegree s), hs, ih, Finset.card_insert_of_notMem he]; push_cast; ring

private theorem sampledDegree_fixed (s : Finset (Fin m)) (e : Fin m) (he : e ∉ s)
    (z y : Fin m → Option Bool) (h : ∀ j, j ≠ e → z j = y j) : sampledDegree s z = sampledDegree s y := by
  apply Finset.sum_congr rfl; intro j hj; rw [h j (by rintro rfl; exact he hj)]

theorem sampledDegree_differences (s : Finset (Fin m)) :
    BoundedDifferences (fun e => if e ∈ s then 1 else 0) (sampledDegree s) := by
  intro e z y h
  change sampledDegree s z ≤ sampledDegree s y + (if e ∈ s then 1 else 0)
  by_cases he : e ∈ s
  · have hf := sampledDegree_fixed (s.erase e) e (Finset.notMem_erase _ _) z y h
    have hz := Finset.add_sum_erase s (fun j => thirdHit (z j)) he
    have hy := Finset.add_sum_erase s (fun j => thirdHit (y j)) he
    change thirdHit (z e) + sampledDegree (s.erase e) z = sampledDegree s z at hz
    change thirdHit (y e) + sampledDegree (s.erase e) y = sampledDegree s y at hy
    rw [if_pos he]; unfold thirdHit at hz hy; split_ifs at hz hy <;> linarith
  · rw [if_neg he, sampledDegree_fixed s e he z y h, add_zero]

/-- For `k>0` remaining neighbors, the actual lower tail at a threshold `h` is
at most `exp(-2*(qk-h)^2/k)` provided `h≤qk`. -/
theorem degree_survival (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (s : Finset (Fin m)) (h : ℝ)
    (hk : 0 < s.card) (hh : h ≤ (q:ℝ)*s.card) :
    productMean (fun _ : Fin m => phaseLaw 0 q le_rfl hq (by simpa using hq'))
      (fun z => if sampledDegree s z ≤ h then 1 else 0) ≤ exp (-2*((q:ℝ)*s.card-h)^2/s.card) := by
  classical
  let μ := phaseLaw 0 q le_rfl hq (by simpa using hq')
  have hs : (∑ e : Fin m, (if e ∈ s then (1:ℝ) else 0)^2) = s.card := by
    simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)]; simp
  have H := bounded_differences_lower (fun _ : Fin m => μ) (sampledDegree s) _ (fun i => by split <;> norm_num)
    (sampledDegree_differences s) ((q:ℝ)*s.card-h) (by linarith) (by rw [hs]; exact_mod_cast hk)
  rw [hs, sampledDegree_mean q hq hq' s] at H; simpa using H

/-- At the manuscript threshold `qD/2`, degree at least `3D/4` has survival
probability at most `exp(-2 q² k/9)`. This suffices for the large-degree cutoff. -/
theorem high_degree_survival (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (s : Finset (Fin m))
    (D : ℝ) (hD : 0 < D) (hk : 3*D/4 ≤ s.card) :
    productMean (fun _ : Fin m => phaseLaw 0 q le_rfl hq (by simpa using hq'))
      (fun z => if sampledDegree s z ≤ (q:ℝ)*D/2 then 1 else 0) ≤ exp (-(2/9 : ℝ)*(q:ℝ)^2*s.card) := by
  have hkpos : (0:ℝ) < s.card := by linarith
  have hqR : (0:ℝ) ≤ q := by exact_mod_cast hq
  have hgap : (q:ℝ)*s.card/3 ≤ (q:ℝ)*s.card - (q:ℝ)*D/2 := by
    have := mul_nonneg hqR (by linarith : (0:ℝ) ≤ 2*(s.card:ℝ)/3 - D/2); linarith
  have hp : 0 ≤ (q:ℝ)*s.card/3 := by positivity
  apply (degree_survival q hq hq' s _ (by exact_mod_cast hkpos) (by linarith)).trans
  apply exp_le_exp.mpr; apply (div_le_iff₀ hkpos).mpr
  have hsq := sq_le_sq' (by linarith : -((q:ℝ)*s.card - (q:ℝ)*D/2) ≤ (q:ℝ)*s.card/3) hgap; nlinarith

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V]

def incidentEdges (l r : Fin m → V) (v : V) : Finset (Fin m) := univ.filter fun e => l e = v ∨ r e = v

def survivesIn (l r : Fin m → V) (G : Finset V) (t : ℝ) (v : V) (z : Fin m → Option Bool) : Bool :=
  decide (v ∈ G ∧ sampledDegree (incidentEdges l r v) z ≤ t)

/-- A changed physical clock can change the survival status of its two endpoints only. -/
theorem survival_local (l r : Fin m → V) (G : Finset V) (t : ℝ) (e : Fin m)
    (z y : Fin m → Option Bool) (h : ∀ j, j ≠ e → z j = y j) :
    (univ.filter (fun v => survivesIn l r G t v z ≠ survivesIn l r G t v y)).card ≤ 2 := by
  classical
  have hs : (univ.filter (fun v => survivesIn l r G t v z ≠ survivesIn l r G t v y)) ⊆ {l e, r e} := by
    intro v hv; by_contra hn
    have he : e ∉ incidentEdges l r v := by simpa [incidentEdges, eq_comm] using hn
    exact (Finset.mem_filter.mp hv).2 (by simp [survivesIn, sampledDegree_fixed _ e he z y h])
  exact (Finset.card_le_card hs).trans (Finset.card_le_two)

/-- At a fixed scale, simultaneous survival of many high-degree vertices is unlikely
although adjacent vertices share a clock. `w` is the charge paid by each survivor
of the tested degree class `G`, with `W` its deterministic upper bound. -/
theorem high_degree_weight_tail (l r : Fin m → V) (G : Finset V) (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (D : ℝ) (hD : 0 < D) (hG : ∀ v ∈ G, 3*D/4 ≤ (incidentEdges l r v).card)
    (w : V → ℝ) (W : ℝ) (hW : 0 < W) (hw : ∀ v, 0 ≤ w v ∧ w v ≤ W)
    (hm : 0 < m) (u : ℝ) (hu : 0 ≤ u) :
    productMean (fun _ : Fin m => phaseLaw 0 q le_rfl hq (by simpa using hq'))
      (fun z => if (∑ v ∈ G, w v * exp (-(2/9:ℝ)*(q:ℝ)^2*(incidentEdges l r v).card)) + u ≤
        eventWeight w (survivesIn l r G ((q:ℝ)*D/2)) z then 1 else 0) ≤
      exp (-u^2/(2*m*W^2)) := by
  let μ := phaseLaw 0 q le_rfl hq (by simpa using hq')
  let flag := survivesIn l r G ((q:ℝ)*D/2)
  let ρ (v : V) := if v ∈ G then exp (-(2/9:ℝ)*(q:ℝ)^2*(incidentEdges l r v).card) else 0
  have prob (v : V) : productMean (fun _ : Fin m => μ) (fun z => if flag v z then 1 else 0) ≤ ρ v := by
    by_cases hv : v ∈ G
    · simpa [flag, survivesIn, hv, ρ, μ] using high_degree_survival q hq hq' (incidentEdges l r v) D hD (hG v hv)
    · simp [flag, survivesIn, hv, ρ, productMean_explicit]
  have hvar : (∑ _ : Fin m, ((2 : ℕ) * W)^2) = (m:ℝ)*(2*W)^2 := by simp
  have hV : 0 < (∑ _ : Fin m, ((2 : ℕ)*W)^2) := by rw [hvar]; positivity
  have H := exceptional_weight_tail (fun _ : Fin m => μ) w flag W hW.le hw (fun _ => 2)
    (fun e z y h => survival_local l r G _ e z y h) ρ prob u hu hV
  have hs : (∑ v, w v * ρ v) = ∑ v ∈ G, w v * exp (-(2/9:ℝ)*(q:ℝ)^2*(incidentEdges l r v).card) := by
    simp only [ρ, mul_ite, mul_zero, ← Finset.sum_filter]; simp
  rw [hs, hvar] at H
  convert H using 2; field_simp

/-- The post-test graph omits edges that arrived in the test interval and all edges
at vertices removed by the test. -/
def nextIncident (l r : Fin m → V) (t : ℝ) (z : Fin m → Option Bool) (v : V) : Finset (Fin m) :=
  (incidentEdges l r v).filter fun e => z e ≠ some false ∧
    sampledDegree (incidentEdges l r (l e)) z ≤ t ∧ sampledDegree (incidentEdges l r (r e)) z ≤ t

omit [Fintype V] in
theorem next_degree_le (l r : Fin m → V) (t : ℝ) (z : Fin m → Option Bool) (v : V) :
    (nextIncident l r t z v).card ≤ (incidentEdges l r v).card := Finset.card_le_card (Finset.filter_subset _ _)

omit [Fintype V] in
theorem positive_next_degree_passes (l r : Fin m → V) (t : ℝ) (z : Fin m → Option Bool) (v : V)
    (hv : 0 < (nextIncident l r t z v).card) : sampledDegree (incidentEdges l r v) z ≤ t := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hv
  obtain ⟨hin, _, hl, hr⟩ := Finset.mem_filter.mp he
  rcases (Finset.mem_filter.mp hin).2 with h | h
  · exact h ▸ hl
  · exact h ▸ hr

end Graph
end MatchingPTAS.Concentration
