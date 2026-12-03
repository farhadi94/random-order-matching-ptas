import MatchingPTAS.SamplingLoadTransfer

/-! # Charging eligible vertices removed by the degree test

An eligible vertex removed at its assigned stage pays real incident load into the
outside set. Each vertex is charged only at the stage where it is removed.
-/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset
variable {n : ℕ}

/-- Exact exchange between the two directions of a cut for undirected stage graphs. -/
theorem crossing_load_eq (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (C U : Finset (Fin n)) :
    ∑ v ∈ C, load N G a (eligible U) v = ∑ u ∈ U, load N G a (eligible C) u := by
  have one (T : Finset (Fin n)) (v : Fin n) : load N G a (eligible T) v = ∑ u ∈ T, kernel N G a v u := by
    rw [load_eq_kernel]; simp only [eligible, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [one]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
  apply Finset.sum_congr rfl; intro i _; exact if_congr (adjacent_symm (G i) w v) rfl rfl

/-- Any vertex subset with at least `P` outgoing outside load at its own removal
stage can have at most the available reverse eligible load divided by `P`. -/
theorem charge_removals (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (C U R : Finset (Fin n)) (hR : R ⊆ C) (stage : Fin n → ℕ) (valid : ∀ v ∈ R, stage v < N)
    (P : ℝ) (pay : ∀ v ∈ R, P ≤ a (stage v) * neighborLoad (G (stage v)) (eligible U) v) :
    (R.card:ℝ)*P ≤ ∑ u ∈ U, load N G a (eligible C) u := by
  have non (v : Fin n) (i : ℕ) : 0 ≤ a i*neighborLoad (G i) (eligible U) v :=
    mul_nonneg (ha i) (neighborLoad_nonneg _ _ (fun w => by unfold eligible; split <;> norm_num) v)
  calc
    _ = ∑ _ ∈ R, P := by simp
    _ ≤ ∑ v ∈ R, load N G a (eligible U) v := Finset.sum_le_sum (fun v hv =>
      (pay v hv).trans (Finset.single_le_sum (s := range N) (a := stage v) (fun i _ => non v i) (mem_range.mpr (valid v hv))))
    _ ≤ ∑ v ∈ C, load N G a (eligible U) v := Finset.sum_le_sum_of_subset_of_nonneg hR
      (fun v _ _ => Finset.sum_nonneg (fun i _ => non v i))
    _ = _ := crossing_load_eq N G a C U

/-- If a stopping-stage vertex has high total degree but bounded eligible degree,
its outside load satisfies the required payment. -/
theorem degree_removal_payment (G : Finset (Edge n)) (v : Fin n) (C : Finset (Fin n))
    (a D P H : ℝ) (ha : 0 ≤ a) (hd : D/4 ≤ neighborLoad G (fun _ => 1) v)
    (hscale : P ≤ a*D) (hc : a*neighborLoad G (eligible C) v ≤ H) :
    P/4-H ≤ a*neighborLoad G (eligible Cᶜ) v := by
  have split : neighborLoad G (fun _ => 1) v = neighborLoad G (eligible C) v + neighborLoad G (eligible Cᶜ) v := by
    unfold neighborLoad; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro w _
    by_cases h : adjacent G v w <;> by_cases c : w ∈ C <;> simp [h, c, eligible]
  rw [split] at hd; nlinarith [mul_nonneg ha (sub_nonneg.mpr hd)]

/-- A global cap outside the exceptional set and an exceptional load budget suffice
for the total reverse load paid by the outside set. -/
theorem outside_load_cap (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (C U E : Finset (Fin n)) (B T : ℝ) (hB : 0 ≤ B)
    (cap : ∀ v ∉ E, load N G a (eligible C) v ≤ B) (err : ∑ v ∈ E, load N G a (eligible C) v ≤ T) :
    ∑ v ∈ U, load N G a (eligible C) v ≤ U.card*B+T := by
  let L := load N G a (eligible C)
  have hn (v : Fin n) : 0 ≤ L v := Finset.sum_nonneg fun i _ =>
    mul_nonneg (ha i) (neighborLoad_nonneg _ _ (fun w => by unfold eligible; split <;> norm_num) v)
  have hp (v : Fin n) : L v ≤ B + (if v ∈ E then L v else 0) := by
    by_cases h : v ∈ E <;> simp [h, hB, cap, L]
  have hh := Finset.sum_le_sum (s := U) (fun v _ => hp v)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter] at hh
  exact hh.trans (add_le_add_right ((Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => (Finset.mem_filter.mp hv).2) (fun v _ _ => hn v)).trans err) _)

end MatchingPTAS.LoadTransfer
