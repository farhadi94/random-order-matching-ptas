import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # One-at-a-time enumeration of bounded physical edge patterns

An array of m physical edges has indices Fin m. For size k use one
base-m counter; only increasing tuples contribute, exactly once per
k-edge subset. The mathematical powerset in the specification is never
constructed by the counter algorithm. -/
namespace MatchingPTAS.Resources

/-- Tail-recursive traversal, retaining one counter and one signed accumulator. -/
def scan {N : ℕ} (f : Fin N → ℤ) (k : ℕ) (hk : k≤N) (acc : ℤ) : ℤ :=
  match k with
  | 0 => acc
  | k+1 => scan f k (by omega) (acc+f ⟨k,hk⟩)

theorem scan_eq {N} (f : Fin N → ℤ) (k) (hk : k≤N) (acc : ℤ) :
    scan f k hk acc = acc + ∑ i : Fin k, f (i.castLE hk) := by
  induction k generalizing acc with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan,ih,Fin.sum_univ_castSucc]
    have e (i : Fin k) : i.castSucc.castLE hk = i.castLE (by omega) := rfl
    have z : (Fin.last k).castLE hk = (⟨k,hk⟩ : Fin N) := rfl
    simp_rw [e,z]; ring

/-- Every intermediate accumulator (apply at any completed prefix of the scan)
has the same linear-in-the-number-of-terms bound, including signed terms. -/
theorem scan_bound {N} (f : Fin N → ℤ) (A : ℤ) (hf : ∀ i, |f i| ≤ A)
    (k) (hk : k ≤ N) (acc : ℤ) : |scan f k hk acc| ≤ |acc| + k*A := by
  rw [scan_eq]
  apply (abs_add_le ..).trans
  apply add_le_add_right
  calc
    _ ≤ ∑ i : Fin k, |f (i.castLE hk)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, A := Finset.sum_le_sum (fun i _ => hf _)
    _ = _ := by simp

def tupleSet {m k : ℕ} (t : Fin k → Fin m) := Finset.univ.image t

def patternScan (m k : ℕ) (term : Finset (Fin m) → ℤ) : ℤ :=
  scan (N:=m^k) (fun code =>
    let tuple := finFunctionFinEquiv.symm code
    if StrictMono tuple then term (tupleSet tuple) else 0) (m^k) le_rfl 0

/-- Actual cursor evaluation sums the requested rooted-pattern function over
every size-k subset of the stored array, regardless of the chosen indexing. -/
theorem patternScan_eq (m k : ℕ) (term : Finset (Fin m) → ℤ) :
    patternScan m k term = ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k, term s := by
  classical
  let F (t : Fin k → Fin m) := if StrictMono t then term (tupleSet t) else 0
  have convert' : patternScan m k term = ∑ t, F t := by
    unfold patternScan
    rw [scan_eq,zero_add]
    exact Equiv.sum_comp (finFunctionFinEquiv (m:=m) (n:=k)).symm F
  rw [convert',show (∑ t, F t) = ∑ t ∈ (Finset.univ : Finset (Fin k → Fin m)).filter StrictMono, term (tupleSet t) by
    simp [F,Finset.sum_filter]]
  apply Finset.sum_bij (fun t _ => tupleSet t)
  · intro t ht
    have mono := (Finset.mem_filter.mp ht).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [tupleSet,Finset.card_image_of_injective _ mono.injective]⟩
  · intro x hx y hy eq
    have card : (tupleSet x).card = k := by simp [tupleSet,Finset.card_image_of_injective _ (Finset.mem_filter.mp hx).2.injective]
    have ex := (tupleSet x).orderEmbOfFin_unique card (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (Finset.mem_filter.mp hx).2
    have ey := (tupleSet x).orderEmbOfFin_unique card (fun i => eq ▸ Finset.mem_image_of_mem y (Finset.mem_univ i))
      (Finset.mem_filter.mp hy).2
    exact ex.trans ey.symm
  · intro s hs
    have hc := (Finset.mem_powersetCard.mp hs).2
    refine ⟨s.orderEmbOfFin hc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(s.orderEmbOfFin hc).strictMono⟩,?_⟩
    exact Finset.image_orderEmbOfFin_univ _ _
  · intros; rfl

/-- A k-edge array cursor has k·b bits when each array index has b bits.
The current pattern itself never has more than k edge labels. -/
theorem pattern_registers {m k b : ℕ} (size : m ≤ 2^b) (c : Fin (m^k)) :
    c.val < 2^(b*k) ∧ (tupleSet (finFunctionFinEquiv.symm c : Fin k → Fin m)).card ≤ k := by
  constructor
  · exact c.isLt.trans_le ((Nat.pow_le_pow_left size k).trans_eq (pow_mul 2 b k).symm)
  · exact (Finset.card_image_le).trans_eq (by simp)

end MatchingPTAS.Resources
