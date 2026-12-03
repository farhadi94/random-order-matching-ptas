import MatchingPTAS.SamplingDegree

/-! # One degree-test step on the actual remaining graph

The degree statistic of interest is post-removal degree. Concentration applies to
pre-removal vertex tests, each affected only by a changed edge's two endpoints. We
relate these quantities pointwise, then separately charge very large old degrees.
-/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset Real
variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}

/-- Very large pre-test degrees can be excluded by the ordinary union bound. -/
theorem huge_degree_union (l r : Fin m → V) (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (D K : ℝ) (hD : 0 < D) (hK : 3*D/4 ≤ K) :
    productMean (fun _ : Fin m => phaseLaw 0 q le_rfl hq (by simpa using hq'))
      (fun z => if ∃ v, K < (incidentEdges l r v).card ∧ sampledDegree (incidentEdges l r v) z ≤ (q:ℝ)*D/2 then 1 else 0) ≤
      (Fintype.card V : ℝ) * exp (-(2/9:ℝ)*(q:ℝ)^2*K) := by
  classical
  let μ := phaseLaw 0 q le_rfl hq (by simpa using hq')
  let event (v : V) (z : Fin m → Option Bool) := K < (incidentEdges l r v).card ∧ sampledDegree (incidentEdges l r v) z ≤ (q:ℝ)*D/2
  let ind (v : V) (z : Fin m → Option Bool) : ℝ := if event v z then 1 else 0
  have hi (v : V) : productMean (fun _ : Fin m => μ) (ind v) ≤ exp (-(2/9:ℝ)*(q:ℝ)^2*K) := by
    by_cases hv : K < (incidentEdges l r v).card
    · have h := high_degree_survival q hq hq' (incidentEdges l r v) D hD (hK.trans hv.le)
      apply le_trans _ (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hv.le (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))))
      simpa [ind, event, hv, μ] using h
    · simp [ind, event, hv, productMean_explicit, exp_nonneg]
  calc
    _ ≤ productMean (fun _ : Fin m => μ) (fun z => ∑ v, ind v z) := by
      apply product_mono; intro z
      change (if ∃ v, event v z then (1:ℝ) else 0) ≤ _
      have hn (v : V) : 0 ≤ ind v z := by unfold ind; split <;> norm_num
      split
      · rename_i hh; obtain ⟨v, hv⟩ := hh
        simpa only [ind, if_pos hv] using Finset.single_le_sum (s := univ) (a := v) (f := fun w => ind w z) (fun w _ => hn w) (mem_univ v)
      · exact Finset.sum_nonneg (fun w _ => hn w)
    _ = _ := product_sum _ ind
    _ ≤ ∑ _ : V, exp (-(2/9:ℝ)*(q:ℝ)^2*K) := Finset.sum_le_sum (fun v _ => hi v)
    _ = _ := by simp

/-- The tested medium-degree class. -/
def mediumDegree (l r : Fin m → V) (d K : ℝ) : Finset V := univ.filter fun v =>
  d < (incidentEdges l r v).card ∧ (incidentEdges l r v).card ≤ K

def preCharge (l r : Fin m → V) (w : V → ℝ) (d K : ℝ) (v : V) : ℝ :=
  if v ∈ mediumDegree l r d K then w v * (incidentEdges l r v).card else 0

def nextHeavy (l r : Fin m → V) (w : V → ℝ) (t d : ℝ) (z : Fin m → Option Bool) : ℝ :=
  ∑ v, if d < (nextIncident l r t z v).card then w v * (nextIncident l r t z v).card else 0

/-- If no huge old vertex passes the test, post-removal large-degree mass is
bounded by the old degrees of medium vertices that passed. This implication is
pointwise, so it never conditions the coordinate law on the no-hub event. -/
theorem nextHeavy_le_survivors (l r : Fin m → V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (t d K : ℝ) (hd : 0 ≤ d) (z : Fin m → Option Bool)
    (hh : ¬∃ v, K < (incidentEdges l r v).card ∧ sampledDegree (incidentEdges l r v) z ≤ t) :
    nextHeavy l r w t d z ≤ eventWeight (preCharge l r w d K) (survivesIn l r (mediumDegree l r d K) t) z := by
  apply Finset.sum_le_sum; intro v _
  have hle : ((nextIncident l r t z v).card : ℝ) ≤ (incidentEdges l r v).card := by exact_mod_cast next_degree_le l r t z v
  by_cases hv : d < (nextIncident l r t z v).card
  · have hp := positive_next_degree_passes l r t z v (by exact_mod_cast hd.trans_lt hv)
    have hu : ((incidentEdges l r v).card : ℝ) ≤ K := le_of_not_gt (fun h => hh ⟨v, h, hp⟩)
    have hG : v ∈ mediumDegree l r d K := by simp [mediumDegree, hv.trans_le hle, hu]
    simpa [hv, survivesIn, preCharge, hG, hp] using mul_le_mul_of_nonneg_left hle (hw v)
  · simp only [if_neg hv]; apply mul_nonneg
    · unfold preCharge; split
      · exact mul_nonneg (hw v) (Nat.cast_nonneg _)
      · exact le_rfl
    · split <;> norm_num

/-- One full large-degree induction step. `W` bounds only the charges of medium old
degrees. The graph may have arbitrarily larger old degrees. -/
theorem next_heavy_tail (l r : Fin m → V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (D d K : ℝ) (hD : 0 < D) (hd : 3*D/4 ≤ d) (hK : d ≤ K)
    (W : ℝ) (hW : 0 < W) (hcap : ∀ v ∈ mediumDegree l r d K, w v * (incidentEdges l r v).card ≤ W)
    (hm : 0 < m) (u : ℝ) (hu : 0 ≤ u) :
    productMean (fun _ : Fin m => phaseLaw 0 q le_rfl hq (by simpa using hq'))
      (fun z => if (∑ v ∈ mediumDegree l r d K, w v * (incidentEdges l r v).card * exp (-(2/9:ℝ)*(q:ℝ)^2*(incidentEdges l r v).card)) + u ≤
        nextHeavy l r w ((q:ℝ)*D/2) d z then 1 else 0) ≤
      exp (-u^2/(2*m*W^2)) + (Fintype.card V : ℝ) * exp (-(2/9:ℝ)*(q:ℝ)^2*K) := by
  classical
  let μ := phaseLaw 0 q le_rfl hq (by simpa using hq')
  let G := mediumDegree l r d K
  let t := (q:ℝ)*D/2
  let a := preCharge l r w d K
  let m0 := ∑ v ∈ G, w v * (incidentEdges l r v).card * exp (-(2/9:ℝ)*(q:ℝ)^2*(incidentEdges l r v).card)
  let M (z : Fin m → Option Bool) : ℝ := if m0 + u ≤ eventWeight a (survivesIn l r G t) z then 1 else 0
  let H (z : Fin m → Option Bool) : ℝ := if ∃ v, K < (incidentEdges l r v).card ∧ sampledDegree (incidentEdges l r v) z ≤ t then 1 else 0
  have ha (v : V) : 0 ≤ a v ∧ a v ≤ W := by
    by_cases hv : v ∈ G
    · simpa [a, preCharge, show v ∈ mediumDegree l r d K from hv] using And.intro (mul_nonneg (hw v) (Nat.cast_nonneg _)) (hcap v hv)
    · simp [a, preCharge, show v ∉ mediumDegree l r d K from hv, hW.le]
  have hg (v : V) (hv : v ∈ G) : 3*D/4 ≤ (incidentEdges l r v).card := hd.trans (Finset.mem_filter.mp hv).2.1.le
  have hsum : (∑ v ∈ G, a v * exp (-(2/9:ℝ)*(q:ℝ)^2*(incidentEdges l r v).card)) = m0 := by
    apply Finset.sum_congr rfl; intro v hv; simp [a, preCharge, show v ∈ mediumDegree l r d K from hv]
  have hm0 := high_degree_weight_tail l r G q hq hq' D hD hg a W hW ha hm u hu
  rw [hsum] at hm0
  have hm' : productMean (fun _ : Fin m => μ) M ≤ exp (-u^2/(2*m*W^2)) := hm0
  have hh' : productMean (fun _ : Fin m => μ) H ≤ (Fintype.card V : ℝ) * exp (-(2/9:ℝ)*(q:ℝ)^2*K) := huge_degree_union l r q hq hq' D K hD (hd.trans hK)
  calc
    _ ≤ productMean (fun _ : Fin m => μ) (fun z => M z + H z) := by
      apply product_mono; intro z
      have hs := nextHeavy_le_survivors l r w hw t d K (by linarith) z
      change (if m0+u ≤ nextHeavy l r w t d z then (1:ℝ) else 0) ≤ _
      unfold M H; split_ifs <;> grind
    _ = _ := product_add _ M H
    _ ≤ _ := add_le_add hm' hh'

end MatchingPTAS.Concentration
