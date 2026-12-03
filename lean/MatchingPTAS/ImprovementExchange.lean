import MatchingPTAS.Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Feasible exchanges of closed components

Start with a matching `M` and any surviving subset `K` of a comparison
matching. A component label is constant on edges of `M ∪ K`. Replacing
the current matching by the surviving comparison matching in any set of
components is feasible. The change is exactly the change in their weights.
The quotient construction below provides such labels on every finite graph.
-/

namespace MatchingPTAS.Improvement

variable {n : ℕ} {ι : Type*}

/-- An edge of `E` cannot join distinct classes. -/
def Closed (key : Fin n → ι) (E : Finset (Edge n)) : Prop :=
  ∀ e ∈ E, key e.lo = key e.hi

theorem Closed.at_vertex {key : Fin n → ι} {E : Finset (Edge n)}
    (h : Closed key E) {e : Edge n} (he : e ∈ E) {v} (hv : e.Incident v) :
    key e.lo = key v := by
  rcases hv with rfl | rfl
  · rfl
  · exact h e he

/-- Canonical labels of connected components, without a path decomposition. -/
def adjacency (E : Finset (Edge n)) (v u : Fin n) : Prop :=
  ∃ e ∈ E, e.Incident v ∧ e.Incident u

def componentKey (E : Finset (Edge n)) (v : Fin n) : Quot (adjacency E) :=
  Quot.mk _ v

theorem componentKey_closed (E : Finset (Edge n)) : Closed (componentKey E) E :=
  fun e he => Quot.sound ⟨e, he, Or.inl rfl, Or.inr rfl⟩

variable [DecidableEq ι]

def inside (key : Fin n → ι) (S : Finset ι) (E : Finset (Edge n)) :=
  E.filter fun e => key e.lo ∈ S

def outside (key : Fin n → ι) (S : Finset ι) (E : Finset (Edge n)) :=
  E.filter fun e => key e.lo ∉ S

def flip (key : Fin n → ι) (S : Finset ι) (M K : Finset (Edge n)) :=
  outside key S M ∪ inside key S K

theorem flip_matching {key : Fin n → ι} (S : Finset ι)
    {M K : Finset (Edge n)} (hM : IsMatching M) (hK : IsMatching K)
    (cM : Closed key M) (cK : Closed key K) : IsMatching (flip key S M K) := by
  intro v e he f hf hev hfv
  rcases Finset.mem_union.mp he with he | he <;>
    rcases Finset.mem_union.mp hf with hf | hf <;>
    obtain ⟨heM, heS⟩ := Finset.mem_filter.mp he <;>
    obtain ⟨hfM, hfS⟩ := Finset.mem_filter.mp hf
  · exact hM v e heM f hfM hev hfv
  · rw [cM.at_vertex heM hev] at heS
    rw [cK.at_vertex hfM hfv] at hfS
    exact (heS hfS).elim
  · rw [cK.at_vertex heM hev] at heS
    rw [cM.at_vertex hfM hfv] at hfS
    exact (hfS heS).elim
  · exact hK v e heM f hfM hev hfv

def value (w : Edge n → ℕ) (E : Finset (Edge n)) : ℕ := ∑ e ∈ E, w e

private theorem outside_disjoint_inside (key : Fin n → ι) (S : Finset ι)
    (M K : Finset (Edge n)) : Disjoint (outside key S M) (inside key S K) :=
  Finset.disjoint_left.mpr (fun _ he hf => (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2)

private theorem split (key : Fin n → ι) (S : Finset ι) (M : Finset (Edge n)) :
    outside key S M ∪ inside key S M = M := by
  ext e; by_cases h : key e.lo ∈ S <;> simp [inside, outside, h]

theorem value_flip (key : Fin n → ι) (S : Finset ι) (M K : Finset (Edge n))
    (w : Edge n → ℕ) :
    value w (flip key S M K) + value w (inside key S M) =
      value w M + value w (inside key S K) := by
  have hm : value w M = value w (outside key S M) + value w (inside key S M) := by
    rw [← split key S M] at ⊢
    simp only [split, value]
    rw [← Finset.sum_union (outside_disjoint_inside key S M M), split]
  have hf : value w (flip key S M K) = value w (outside key S M) + value w (inside key S K) :=
    Finset.sum_union (outside_disjoint_inside key S M K)
  omega

/-- Integer weight makes any strict local improvement worth at least one. -/
theorem improves {key : Fin n → ι} (S : Finset ι) {M K : Finset (Edge n)}
    {w : Edge n → ℕ} (hM : IsMatching M) (hK : IsMatching K)
    (cM : Closed key M) (cK : Closed key K)
    (gain : value w (inside key S M) < value w (inside key S K)) :
    IsMatching (flip key S M K) ∧ value w M + 1 ≤ value w (flip key S M K) := by
  have := value_flip key S M K w
  exact ⟨flip_matching S hM hK cM cK, by omega⟩

omit [DecidableEq ι] in
/-- Two distinct classes use disjoint vertex sets even when the two active
edges are taken from different matchings of the component graph. -/
theorem distinct_labels_disjoint {key : Fin n → ι} {M K : Finset (Edge n)}
    (cM : Closed key M) (cK : Closed key K) {e f : Edge n}
    (he : e ∈ M) (hf : f ∈ K) (hne : key e.lo ≠ key f.lo) :
    ¬ ∃ v, e.Incident v ∧ f.Incident v := by
  rintro ⟨v, hev, hfv⟩
  exact hne ((cM.at_vertex he hev).trans (cK.at_vertex hf hfv).symm)

/-- Integrate over an arbitrary finite partition into closed classes. After
deleting comparison edges `P ∖ K`, each positively contributing class gives
an actual matching of weight at least `value w M + 1`. The count times the
per-class bound pays for the entire gap after deletion. -/
theorem many_improvements {key : Fin n → ι} (labels : Finset ι)
    {M P K : Finset (Edge n)} (hM : IsMatching M) (hP : IsMatching P)
    (hK : K ⊆ P) (cM : Closed key M) (cK : Closed key K)
    (covers : ∀ e ∈ M ∪ K, key e.lo ∈ labels) (w : Edge n → ℕ) (cap : ℕ)
    (cap_bound : ∀ i ∈ labels, value w (inside key {i} K) ≤ cap) :
    ∃ good ⊆ labels,
      value w P ≤ value w M + value w (P \ K) + good.card * cap ∧
      ∀ i ∈ good, IsMatching (flip key {i} M K) ∧
         value w M + 1 ≤ value w (flip key {i} M K) := by
  let old (i : ι) := value w (inside key {i} M)
  let newWeight (i : ι) := value w (inside key {i} K)
  let good := labels.filter (fun i => old i < newWeight i)
  have partition (E : Finset (Edge n)) (h : E ⊆ M ∪ K) :
      (∑ i ∈ labels, value w (inside key {i} E)) = value w E := by
    simpa only [inside, Finset.mem_singleton, value] using
      (Finset.sum_fiberwise_of_maps_to (fun e he => covers e (h he)) w :
        (∑ i ∈ labels, ∑ e ∈ E with key e.lo = i, w e) = ∑ e ∈ E, w e)
  have hsum : (∑ i ∈ labels, newWeight i) ≤
      ∑ i ∈ labels, (old i + if old i < newWeight i then cap else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : old i < newWeight i
    · have hc : newWeight i ≤ cap := cap_bound i hi
      rw [if_pos h]
      omega
    · rw [if_neg h, Nat.add_zero]
      omega
  have hg : (∑ i ∈ labels, if old i < newWeight i then cap else 0) = good.card * cap := by
    rw [← Finset.sum_filter]
    simp [good]
  have ho : (∑ i ∈ labels, old i) = value w M := partition _ Finset.subset_union_left
  have hn : (∑ i ∈ labels, newWeight i) = value w K := partition _ Finset.subset_union_right
  have hc : value w (P \ K) + value w K = value w P := Finset.sum_sdiff hK
  rw [Finset.sum_add_distrib, hg, ho, hn] at hsum
  refine ⟨good, Finset.filter_subset .., by omega, ?_⟩
  intro i hi
  exact improves {i} hM (hP.mono hK) cM cK (Finset.mem_filter.mp hi).2

end MatchingPTAS.Improvement
