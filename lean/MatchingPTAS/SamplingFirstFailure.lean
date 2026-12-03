import MatchingPTAS.SamplingThreshold

/-! # Charging exceptional eligible load to the first failed stage

A vertex can fail many times. Its ordinary after-failure cost is assigned to its
first failure. Large-degree mass is summed over stages and vertices just once.
-/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def failures (E : ℕ → Finset V) (N : ℕ) := (range N).biUnion E

def firstFailure (E : ℕ → Finset V) (N : ℕ) (v : V) :=
  if h : ∃ i ∈ range N, v ∈ E i then Nat.find h else N

omit [Fintype V] in
private theorem firstFailure_spec (E : ℕ → Finset V) (N : ℕ) (v : V) (hv : v ∈ failures E N) :
    firstFailure E N v < N ∧ v ∈ E (firstFailure E N v) ∧ ∀ j < firstFailure E N v, v ∉ E j := by
  have h : ∃ i ∈ range N, v ∈ E i := mem_biUnion.mp hv
  simp only [firstFailure, dif_pos h]
  have hb := (Nat.find_spec h).1
  exact ⟨mem_range.mp hb, (Nat.find_spec h).2, fun j hj hE => Nat.find_min h hj ⟨mem_range.mpr (hj.trans (mem_range.mp hb)), hE⟩⟩

/-- Remaining ordinary cost of vertex removed for the first time at stage `i`. -/
def tailAllowance (a D : ℕ → ℝ) (N i : ℕ) := ∑ j ∈ range N, if i ≤ j then a j*D j else 0

private theorem prefix_from_filter (f : ℕ → ℝ) (N i : ℕ) (hi : i ≤ N) :
    (∑ j ∈ range N, if j < i then f j else 0) = prefixLoad f i := by
  rw [← Finset.sum_filter]; unfold prefixLoad; congr 1; ext j; simp; omega

/-- At a single vertex, separate the good prefix, the ordinary degree allowances
after its first failure, and the heavy-degree excess on all stages. -/
private theorem first_load_split (N i : ℕ) (hi : i ≤ N) (a D k e : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hD : ∀ j, 0 ≤ D j) (hk : ∀ j, 0 ≤ k j) (he : ∀ j, e j ≤ k j) :
    prefixLoad (fun j => a j*e j) N ≤ prefixLoad (fun j => a j*e j) i + tailAllowance a D N i +
        ∑ j ∈ range N, a j*(if D j < k j then k j else 0) := by
  have h(j : ℕ) : a j*e j ≤ (if j < i then a j*e j else 0) + (if i ≤ j then a j*D j else 0) + a j*(if D j < k j then k j else 0) := by
    by_cases hj : j < i
    · simp [hj, Nat.not_le.mpr hj]; split_ifs <;> first | exact mul_nonneg (ha j) (hk j) | simp
    · have hj' := Nat.le_of_not_gt hj; simp only [if_neg hj, if_pos hj', zero_add]
      by_cases hh : D j < k j
      · rw [if_pos hh]; linarith [mul_le_mul_of_nonneg_left (he j) (ha j), mul_nonneg (ha j) (hD j)]
      · rw [if_neg hh, mul_zero, add_zero]; exact mul_le_mul_of_nonneg_left ((he j).trans (le_of_not_gt hh)) (ha j)
  have H := Finset.sum_le_sum (s := range N) (fun j _ => h j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, prefix_from_filter _ N i hi] at H
  exact H

/-- Aggregate ledger for the union of failed vertices. `e` and `k` are eligible
and total physical neighbor counts, and `T j` bounds the weighted large-degree
mass at stage `j`. `pre` is the eligible-load cap before a vertex's first failure. -/
theorem first_failure_load (N : ℕ) (E : ℕ → Finset V) (W : V → ℝ) (hW : ∀ v, 0 ≤ W v)
    (a D b T : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hD : ∀ j, 0 ≤ D j)
    (k e : ℕ → V → ℝ) (hk : ∀ j v, 0 ≤ k j v) (he : ∀ j v, e j v ≤ k j v)
    (M : ℝ) (hM : 0 ≤ M)
    (pre : ∀ v ∈ failures E N, prefixLoad (fun j => a j*e j v) (firstFailure E N v) ≤ M)
    (bad : ∀ j < N, ∑ v ∈ E j, W v ≤ b j)
    (heavy : ∀ j < N, ∑ v, W v*(if D j < k j v then k j v else 0) ≤ T j) :
    ∑ v ∈ failures E N, W v*(1+prefixLoad (fun j => a j*e j v) N) ≤
      (∑ i ∈ range N, b i*(1+M+tailAllowance a D N i)) + ∑ j ∈ range N, a j*T j := by
  classical
  let F := failures E N
  let f := firstFailure E N
  let c (i : ℕ) := 1+M+tailAllowance a D N i
  let t (j : ℕ) (v : V) := if D j < k j v then k j v else 0
  have ht (j : ℕ) (v : V) : 0 ≤ t j v := by unfold t; split <;> grind
  have hc (i : ℕ) : 0 ≤ c i := by
    have ht' : 0 ≤ tailAllowance a D N i := Finset.sum_nonneg (fun j _ => by split <;> first | exact mul_nonneg (ha j) (hD j) | exact le_rfl)
    dsimp [c]; linarith
  have maps : ∀ v ∈ F, f v ∈ range N := fun v hv => mem_range.mpr (firstFailure_spec E N v hv).1
  have point (v : V) (hv : v ∈ F) : W v*(1+prefixLoad (fun j => a j*e j v) N) ≤
      W v*c (f v) + W v*∑ j ∈ range N, a j*t j v := by
    have hw := first_load_split N (f v) (mem_range.mp (maps v hv)).le a D (fun j => k j v) (fun j => e j v) ha hD (fun j => hk j v) (fun j => he j v)
    rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ (hW v)
    have hp := pre v hv; dsimp [c, t, f] at *; linarith
  have firstCharge : ∑ v ∈ F, W v*c (f v) ≤ ∑ i ∈ range N, b i*c i := by
    rw [← Finset.sum_fiberwise_of_maps_to maps (fun v => W v*c (f v))]
    apply Finset.sum_le_sum; intro i hi
    let A := F.filter fun v => f v = i
    have sub : A ⊆ E i := by
      intro v hv; obtain ⟨hF, hf⟩ := mem_filter.mp hv
      exact hf ▸ (firstFailure_spec E N v hF).2.1
    have hn : (∑ v ∈ A, W v) ≤ b i := (Finset.sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => hW v)).trans (bad i (mem_range.mp hi))
    calc
      _ = ∑ v ∈ A, W v*c i := by apply Finset.sum_congr rfl; intro v hv; rw [(mem_filter.mp hv).2]
      _ = _ := (Finset.sum_mul A W (c i)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (hc i)
  have heavyCharge : ∑ v ∈ F, W v*(∑ j ∈ range N, a j*t j v) ≤ ∑ j ∈ range N, a j*T j := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro j hj
    calc
      _ = ∑ v ∈ F, a j*(W v*t j v) := by apply Finset.sum_congr rfl; intro v _; ring
      _ = _ := (Finset.mul_sum F _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg (fun v => mul_nonneg (hW v) (ht j v))).trans (heavy j (mem_range.mp hj))) (ha j)
  have H := Finset.sum_le_sum (s := F) point
  rw [Finset.sum_add_distrib] at H
  exact H.trans (add_le_add firstCharge heavyCharge)

omit [Fintype V] in
/-- Choose the prefix cap in `first_failure_load` from the stopping test. -/
theorem first_prefix_cap (N : ℕ) (E : ℕ → Finset V) (v : V) (hv : v ∈ failures E N)
    (truth obs tol elig : ℕ → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (htol : ∀ i, 0 ≤ tol i)
    (good : ∀ i < N, v ∉ E i → |truth i - obs i| ≤ tol i)
    (inc : ∀ i < N, truth i ≤ θ*(1+prefixLoad truth i))
    (live : ∀ i < N, truth i ≠ 0 → prefixLoad obs i ≤ 1)
    (he : ∀ i, elig i ≤ 2*truth i) :
    prefixLoad elig (firstFailure E N v) ≤ 2*(1+prefixLoad tol N+θ*(2+prefixLoad tol N)) := by
  let i := firstFailure E N v
  have hh := firstFailure_spec E N v hv
  have pre := stopped_prefix_upper truth obs tol θ hθ htol N i hh.1.le inc live
    (fun j hj => good j (hj.trans hh.1) (hh.2.2 j hj))
  calc
    _ ≤ ∑ j ∈ range i, 2*truth j := Finset.sum_le_sum (fun j _ => he j)
    _ = _ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left pre (by norm_num)

end MatchingPTAS.LoadTransfer
