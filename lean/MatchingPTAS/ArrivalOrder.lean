import Mathlib.Data.Finset.Sort
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Linarith

/-! Coupling uniform order with discrete arrival clocks. The sorting and relabeling
argument generalizes the project's earlier three-category clock coupling to every
grid size. A uniform grid can realize stages of arbitrary dyadic lengths. -/
noncomputable section
namespace MatchingPTAS.ArrivalOrder

variable {K : ℕ}
def categoryKey {n : ℕ} (z : Fin n → Fin (K+1)) (i : Fin n) : ℕ :=
  (z i).val * (n+1) + i.val

lemma categoryKey_injective {n : ℕ} (z : Fin n → Fin (K+1)) :
    Function.Injective (categoryKey z) := by
  intro i j h
  have he := congrArg (fun a => a % (n+1)) h
  simp only [categoryKey, Nat.add_mod, Nat.mul_mod, Nat.mod_self, mul_zero,
    Nat.zero_mod, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.isLt),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_lt j.isLt)] at he
  exact Fin.ext he

def categorySort {n : ℕ} (z : Fin n → Fin (K+1)) : Equiv.Perm (Fin n) := by
  letI : LinearOrder (ULift.{0} (Fin n)) := LinearOrder.lift'
    (fun i : ULift.{0} (Fin n) => categoryKey z i.down) ((categoryKey_injective z).comp ULift.down_injective)
  exact (Fintype.orderIsoFinOfCardEq (ULift.{0} (Fin n))
    (show Fintype.card (ULift.{0} (Fin n)) = n by simp)).toEquiv.trans Equiv.ulift

lemma categoryKey_sort_mono {n : ℕ} (z : Fin n → Fin (K+1)) :
    Monotone (fun i => categoryKey z (categorySort z i)) := by
  let _ : LinearOrder (ULift.{0} (Fin n)) := LinearOrder.lift'
    (fun i : ULift.{0} (Fin n) => categoryKey z i.down) ((categoryKey_injective z).comp ULift.down_injective)
  intro i j hij
  let e := Fintype.orderIsoFinOfCardEq (ULift.{0} (Fin n))
    (show Fintype.card (ULift.{0} (Fin n)) = n by simp)
  exact e.map_rel_iff'.mpr hij

lemma category_of_key_le {n : ℕ} (z : Fin n → Fin (K+1)) (i j : Fin n)
    (h : categoryKey z i ≤ categoryKey z j) : z i ≤ z j := by
  change (z i).val ≤ (z j).val
  unfold categoryKey at h
  have hi := i.isLt
  have hj := j.isLt
  by_contra hn
  have hz : (z j).val + 1 ≤ (z i).val := by omega
  have hp := Nat.mul_le_mul_right (n+1) hz
  nlinarith

theorem categorySort_monotone {n : ℕ} (z : Fin n → Fin (K+1)) :
    Monotone (fun i => z (categorySort z i)) := by
  intro i j hij
  exact category_of_key_le z _ _ (categoryKey_sort_mono z hij)

/-- A random relabeling of the positions gives the stream order. -/
def streamOrder {n : ℕ} (z : Fin n → Fin (K+1)) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) := (categorySort z).trans π

/-- Every original label reads the one clock assigned to its position. -/
def labelClocks {n : ℕ} (z : Fin n → Fin (K+1)) (π : Equiv.Perm (Fin n)) : Fin n → Fin (K+1) :=
  fun b => z (π.symm b)

@[simp] lemma labelClocks_streamOrder {n : ℕ} (z : Fin n → Fin (K+1))
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    labelClocks z π (streamOrder z π i) = z (categorySort z i) := by
  simp [labelClocks, streamOrder]

theorem coupled_order_monotone {n : ℕ} (z : Fin n → Fin (K+1))
    (π : Equiv.Perm (Fin n)) :
    Monotone (fun i => labelClocks z π (streamOrder z π i)) := by
  simpa only [labelClocks_streamOrder] using categorySort_monotone z


/-- A permutation preserves uniform probability on any finite type. -/
private theorem map_uniform_perm {α : Type*} [Fintype α] [Nonempty α] (e : Equiv.Perm α) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype α := by
  classical
  apply PMF.ext
  intro b
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply]
  rw [tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : b ≠ e a := fun h => ha (e.injective (h.symm.trans (e.apply_symm_apply b).symm))
    simp [hne]


private def reorder {n : ℕ} (z : Fin n → Fin (K+1)) : Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun := streamOrder z
  invFun := fun σ => (categorySort z).symm.trans σ
  left_inv := by intro π; ext i; simp [streamOrder]
  right_inv := by intro π; ext i; simp [streamOrder]

/-- Conditional on all the initially drawn clock values, independently labeling
the sorted positions yields a uniform original-edge permutation. The interval
counts can therefore be drawn independently of the incoming stream order. -/
theorem uniform_order_given_clocks {n : ℕ} (z : Fin n → Fin (K+1)) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (streamOrder z) =
      PMF.uniformOfFintype (Equiv.Perm (Fin n)) := map_uniform_perm (reorder z)

private def relabel {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Fin (K+1)) where
  toFun := fun z => labelClocks z π
  invFun := fun z => labelClocks z π.symm
  left_inv := by intro z; ext i; simp [labelClocks]
  right_inv := by intro z; ext i; simp [labelClocks]

/-- Conditional on the relabeling permutation, the clocks on original labels
are jointly uniform on the product grid. -/
theorem uniform_clocks_given_labels {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (PMF.uniformOfFintype (Fin n → Fin (K+1))).map (fun z => labelClocks z π) =
      PMF.uniformOfFintype (Fin n → Fin (K+1)) := map_uniform_perm (relabel π)

end MatchingPTAS.ArrivalOrder
