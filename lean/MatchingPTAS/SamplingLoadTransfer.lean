import MatchingPTAS.Model
import Mathlib.Tactic

/-! # Transferring accumulated neighbor load along the physical edges

The active graph may differ at every stage. After fixing the realized stages,
its time-weighted adjacency matrix is symmetric, so the sum of root errors on
eligible vertices charges the eligible load at the opposite endpoint.
-/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset
variable {n : ℕ}

def adjacent (G : Finset (Edge n)) (v w : Fin n) : Prop :=
  ∃ e ∈ G, (e.lo = v ∧ e.hi = w) ∨ (e.lo = w ∧ e.hi = v)

instance (G : Finset (Edge n)) (v w : Fin n) : Decidable (adjacent G v w) :=
  inferInstanceAs (Decidable (∃ e ∈ G, (e.lo = v ∧ e.hi = w) ∨ (e.lo = w ∧ e.hi = v)))

theorem adjacent_symm (G : Finset (Edge n)) (v w : Fin n) : adjacent G v w ↔ adjacent G w v := by
  constructor <;> rintro ⟨e, he, hh⟩ <;> exact ⟨e, he, hh.symm⟩

def neighborLoad (G : Finset (Edge n)) (h : Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ w, if adjacent G v w then h w else 0

def load (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (h : Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ i ∈ range N, a i * neighborLoad (G i) h v

def eligible (C : Finset (Fin n)) (w : Fin n) : ℝ := if w ∈ C then 1 else 0

def kernel (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (v w : Fin n) : ℝ :=
  ∑ i ∈ range N, if adjacent (G i) v w then a i else 0

theorem load_eq_kernel (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (h : Fin n → ℝ) (v : Fin n) :
    load N G a h v = ∑ w, kernel N G a v w * h w := by
  unfold load neighborLoad kernel; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _; apply Finset.sum_congr rfl; intro i _; by_cases he : adjacent (G i) v w <;> simp [he]

theorem neighborLoad_nonneg (G : Finset (Edge n)) (h : Fin n → ℝ) (hh : ∀ w, 0 ≤ h w) (v : Fin n) : 0 ≤ neighborLoad G h v :=
  Finset.sum_nonneg fun w _ => by split <;> grind

theorem neighborLoad_antitone {S T : Finset (Edge n)} (hST : S ⊆ T) (h : Fin n → ℝ) (hh : ∀ w, 0 ≤ h w) (v : Fin n) :
    neighborLoad S h v ≤ neighborLoad T h v := by
  apply Finset.sum_le_sum; intro w _; have hstep : adjacent S v w → adjacent T v w := by rintro ⟨e, he, hw⟩; exact ⟨e, hST he, hw⟩
  split_ifs <;> grind

theorem eligible_load_le (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : Fin n → ℝ) (C : Finset (Fin n)) (hh : ∀ w, eligible C w ≤ 2*h w) (v : Fin n) :
    load N G a (eligible C) v ≤ 2*load N G a h v := by
  rw [load_eq_kernel, load_eq_kernel, Finset.mul_sum]
  apply Finset.sum_le_sum; intro w _
  have hk : 0 ≤ kernel N G a v w := Finset.sum_nonneg (fun i _ => by split <;> grind)
  nlinarith [mul_le_mul_of_nonneg_left (hh w) hk]

/-- The exact physical-edge transposition bound used by the sampling lemma. -/
theorem transposed_error (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : Fin n → ℝ) (C : Finset (Fin n)) :
    ∑ v ∈ C, |load N G a h v - load N G a (eligible C) v| ≤
      ∑ w, |h w - eligible C w| * load N G a (eligible C) w := by
  let K := kernel N G a
  have hk (v w) : 0 ≤ K v w := Finset.sum_nonneg (fun i _ => by split <;> grind)
  have sym (v w) : K v w = K w v := by apply Finset.sum_congr rfl; intro i _; exact if_congr (adjacent_symm (G i) v w) rfl rfl
  have elig (w : Fin n) : (∑ v ∈ C, K v w) = load N G a (eligible C) w := by
    rw [load_eq_kernel]; simp only [eligible, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]; simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]; exact Finset.sum_congr rfl (fun v _ => sym v w)
  have hv (v : Fin n) : |load N G a h v - load N G a (eligible C) v| ≤ ∑ w, K v w * |h w - eligible C w| := by
    rw [load_eq_kernel, load_eq_kernel, ← Finset.sum_sub_distrib]
    calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
         _ = _ := Finset.sum_congr rfl fun w _ => by rw [← mul_sub, abs_mul, abs_of_nonneg (hk v w)]
  calc
    _ ≤ _ := Finset.sum_le_sum (fun v _ => hv v)
    _ = _ := by rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w _; rw [← Finset.sum_mul, elig, mul_comm]

/-- Normal vertices contribute their uniformly bounded eligible load times the
`ℓ¹` score error; exceptional vertices contribute the ledger for their first failures. -/
theorem error_from_exception_budget (N : ℕ) (G : ℕ → Finset (Edge n)) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : Fin n → ℝ) (C E : Finset (Fin n)) (B L T : ℝ) (hB : 0 ≤ B)
    (normal : ∀ v ∉ E, load N G a (eligible C) v ≤ B)
    (herr : ∑ v, |h v - eligible C v| ≤ L)
    (exc : ∑ v ∈ E, (1+|h v-eligible C v|)*(1+load N G a (eligible C) v) ≤ T) :
    ∑ v ∈ C, |load N G a h v - load N G a (eligible C) v| ≤ B*L + T := by
  have non (v : Fin n) : 0 ≤ load N G a (eligible C) v := Finset.sum_nonneg fun i _ =>
    mul_nonneg (ha i) (neighborLoad_nonneg (G i) (eligible C) (fun w => by unfold eligible; split <;> norm_num) v)
  apply (transposed_error N G a ha h C).trans
  have point (v : Fin n) : |h v-eligible C v| * load N G a (eligible C) v ≤
      B*|h v-eligible C v| + (if v ∈ E then (1+|h v-eligible C v|)*(1+load N G a (eligible C) v) else 0) := by
    by_cases hv : v ∈ E
    · rw [if_pos hv]; nlinarith [non v, abs_nonneg (h v-eligible C v), mul_nonneg hB (abs_nonneg (h v-eligible C v))]
    · rw [if_neg hv, add_zero, mul_comm B]; exact mul_le_mul_of_nonneg_left (normal v hv) (abs_nonneg _)
  have H := Finset.sum_le_sum (s := univ) (fun v _ => point v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at H
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at H
  exact H.trans (add_le_add (mul_le_mul_of_nonneg_left herr hB) exc)

end MatchingPTAS.LoadTransfer
