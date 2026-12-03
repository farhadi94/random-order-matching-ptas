import MatchingPTAS.ImprovementExchange
import Mathlib.Data.Finset.Max

/-! # Packing improvements with disjoint closed neighborhoods

A local isolation event on a vertex set reads all bits in its closed
neighborhood. We derive the separation bound in the seed lemma from the
sizes of the vertex sets, the degree bound, and vertex disjointness.
-/

namespace MatchingPTAS.Improvement

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

/-- The sets indexed by a finite family are pairwise disjoint. -/
def Separated (S : Finset I) (readSet : I → Finset V) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (readSet i) (readSet j)

omit [DecidableEq V] in
private theorem separated_insert {S : Finset I} {readSet : I → Finset V}
    {i : I} (old : Separated S readSet)
    (fresh : ∀ j ∈ S, Disjoint (readSet i) (readSet j)) :
    Separated (insert i S) readSet := by
  intro u hu v hv hne
  rcases Finset.mem_insert.mp hu with hui | hsu
  · subst u
    exact (Finset.mem_insert.mp hv).elim (fun h => (hne h.symm).elim) (fresh v)
  · rcases Finset.mem_insert.mp hv with hvi | hsv
    · subst v
      exact (fresh u hsu).symm
    · exact old u hsu v hsv hne

/-- A maximal disjoint subfamily covers the entire incidence family by
overlaps. If sets have width `A` and each point occurs at most `B` times,
some disjoint subfamily retains at least a `1/(A·B)` fraction. -/
theorem pack_reads (all : Finset I) (readSet : I → Finset V) (A B : ℕ)
    (hn : ∀ i ∈ all, (readSet i).Nonempty)
    (width : ∀ i ∈ all, (readSet i).card ≤ A)
    (load : ∀ v, (all.filter fun i => v ∈ readSet i).card ≤ B) :
    ∃ chosen ⊆ all, Separated chosen readSet ∧
      all.card ≤ chosen.card * (A * B) := by
  classical
  let families := all.powerset.filter fun S => Separated S readSet
  have he : ∅ ∈ families := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  obtain ⟨chosen, hc, hmax⟩ := families.exists_max_image Finset.card ⟨∅, he⟩
  obtain ⟨hcsub, sep⟩ := Finset.mem_filter.mp hc
  have hsub : chosen ⊆ all := Finset.mem_powerset.mp hcsub
  let conflicts (j : I) := (readSet j).biUnion (fun v => all.filter (fun i => v ∈ readSet i))
  have hcover : all ⊆ chosen.biUnion conflicts := by
    intro i hi
    by_cases hich : i ∈ chosen
    · obtain ⟨v, hv⟩ := hn i hi
      exact Finset.mem_biUnion.mpr ⟨i, hich, Finset.mem_biUnion.mpr
        ⟨v, hv, Finset.mem_filter.mpr ⟨hi, hv⟩⟩⟩
    · by_contra notmem
      have fresh : ∀ j ∈ chosen, Disjoint (readSet i) (readSet j) := by
        intro j hj
        apply Finset.disjoint_left.mpr
        intro v hvi hvj
        exact notmem (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr
          ⟨v, hvj, Finset.mem_filter.mpr ⟨hi, hvi⟩⟩⟩)
      have hin : insert i chosen ∈ families := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi hsub), separated_insert sep fresh⟩
      have hcard := hmax _ hin
      rw [Finset.card_insert_of_notMem hich] at hcard
      omega
  have bound (j : I) (hj : j ∈ chosen) : (conflicts j).card ≤ A * B := by
    calc
      (conflicts j).card ≤ ∑ v ∈ readSet j, (all.filter fun i => v ∈ readSet i).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ readSet j, B := Finset.sum_le_sum fun v _ => load v
      _ = (readSet j).card * B := by simp
      _ ≤ A * B := Nat.mul_le_mul_right B (width j (hsub hj))
  refine ⟨chosen, hsub, sep, ?_⟩
  calc
    all.card ≤ (chosen.biUnion conflicts).card := Finset.card_le_card hcover
    _ ≤ ∑ j ∈ chosen, (conflicts j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ chosen, A * B := Finset.sum_le_sum bound
    _ = chosen.card * (A * B) := by simp

/-- A local event asks for bits on its vertices and on every neighbor. -/
def footprint (hood : V → Finset V) (support : I → Finset V) (i : I) :=
  (support i).biUnion hood

/-- Disjoint improvement supports of size ≤`L` and closed neighborhoods
of size ≤`D` have a subfamily of density ≥`1/(L·D²)` with disjoint
read sets. This does not assume an a priori bound on the conflict graph. -/
theorem pack_closed_neighborhoods (all : Finset I) (support : I → Finset V)
    (hood : V → Finset V) (L D : ℕ) (self : ∀ v, v ∈ hood v)
    (symm : ∀ u v, v ∈ hood u → u ∈ hood v)
    (hd : ∀ v, (hood v).card ≤ D) (sep : Separated all support)
    (nonempty : ∀ i ∈ all, (support i).Nonempty)
    (hL : ∀ i ∈ all, (support i).card ≤ L) :
    ∃ chosen ⊆ all, Separated chosen (footprint hood support) ∧
      all.card ≤ chosen.card * ((L * D) * D) := by
  classical
  apply pack_reads all (footprint hood support) (L * D) D
  · intro i hi
    obtain ⟨v, hv⟩ := nonempty i hi
    exact ⟨v, Finset.mem_biUnion.mpr ⟨v, hv, self v⟩⟩
  · intro i hi
    calc
      (footprint hood support i).card ≤ ∑ v ∈ support i, (hood v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ support i, D := Finset.sum_le_sum fun v _ => hd v
      _ = (support i).card * D := by simp
      _ ≤ L * D := Nat.mul_le_mul_right D (hL i hi)
  · intro v
    let readers := all.filter (fun i => v ∈ footprint hood support i)
    have witness : ∀ i ∈ readers, ∃ u ∈ support i, u ∈ hood v := by
      intro i hi
      obtain ⟨u, hu, hv⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hi).2
      exact ⟨u, hu, symm u v hv⟩
    let pick (i : I) := if h : i ∈ readers then (witness i h).choose else v
    have hp (i : I) (hi : i ∈ readers) : pick i ∈ support i ∧ pick i ∈ hood v := by
      simpa [pick, hi] using (witness i hi).choose_spec
    apply Nat.le_trans _ (hd v)
    apply Finset.card_le_card_of_injOn pick
    · exact fun i hi => (hp i hi).2
    · intro i hi j hj eq
      by_contra hne
      have dis := sep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
      exact Finset.disjoint_left.mp dis (hp i hi).1 (eq ▸ (hp j hj).1)

/-- Closed neighborhoods for the paper's canonical undirected edge model. -/
noncomputable def closedNeighborhood {n : ℕ} (E : Finset (Edge n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => u = v ∨ adjacency E v u)

theorem mem_closedNeighborhood {n : ℕ} {E : Finset (Edge n)} {u v : Fin n} :
    u ∈ closedNeighborhood E v ↔ u = v ∨ adjacency E v u := by
  classical
  simp [closedNeighborhood]

/-- In a degree-`d` graph the random-bit sets for a subfamily of the
vertex-disjoint improvements are disjoint, with explicit loss
`(L+1)(d+1)^2` for paths/cycles with at most `L+1` vertices. -/
theorem pack_improvement_vertices {n : ℕ} (E : Finset (Edge n)) (all : Finset I)
    (vertices : I → Finset (Fin n)) (lengthBound d : ℕ)
    (degree : ∀ v, (closedNeighborhood E v).card ≤ d + 1)
    (sep : Separated all vertices) (hn : ∀ i ∈ all, (vertices i).Nonempty)
    (size : ∀ i ∈ all, (vertices i).card ≤ lengthBound + 1) :
    ∃ chosen ⊆ all, Separated chosen (footprint (closedNeighborhood E) vertices) ∧
        all.card ≤ chosen.card * ((lengthBound + 1) * (d + 1) * (d + 1)) := by
  apply pack_closed_neighborhoods all vertices _ _ _ (fun _ => mem_closedNeighborhood.mpr (.inl rfl)) _ degree sep hn size
  intro u v hv
  apply mem_closedNeighborhood.mpr
  rcases mem_closedNeighborhood.mp hv with h | ⟨e, he, hu, hv⟩
  · exact .inl h.symm
  · exact .inr ⟨e, he, hv, hu⟩

end MatchingPTAS.Improvement
