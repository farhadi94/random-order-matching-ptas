import MatchingPTAS.ImprovementGeometry

/-! # The linear and cyclic alternation of the ordered comparison edges -/
namespace MatchingPTAS.Improvement
open SimpleGraph
open scoped Sym2
variable {V : Type*} {G A : SimpleGraph V}

def markedAt {a b : V} (p : G.Walk a b) (marked : SimpleGraph V) (i : ℕ) : Prop :=
  marked.Adj (p.getVert i) (p.getVert (i+1))

/-- Neighboring positions of every trail in an alternating graph have
opposite colors. A trail suffices, even if the walk revisits a vertex. -/
theorem next_opposite (alt : G.IsAlternating A) {a b : V} (p : G.Walk a b)
    (ht : p.IsTrail) {i : ℕ} (bound : i + 1 < p.length) :
    markedAt p A (i+1) ↔ ¬ markedAt p A i := by
  have hi : i < p.edges.length := by simp; omega
  have hj : i+1 < p.edges.length := by simpa using bound
  have hne : p.getVert i ≠ p.getVert (i+2) := by
    intro h
    have he : p.edges[i] = p.edges[i+1] := by
      rw [Walk.getElem_edges hi, Walk.getElem_edges hj, h, Sym2.eq_swap]
    have := ht.edges_nodup.getElem_inj_iff.mp he
    omega
  have h := alt hne.symm (p.adj_getVert_succ bound) (p.adj_getVert_succ (by omega : i < p.length)).symm
  exact h.trans (not_congr (A.adj_comm _ _))

/-- The edge at index `i` has the starting color exactly at even indices. -/
theorem parity_from_start (alt : G.IsAlternating A) {a b : V} (p : G.Walk a b)
    (ht : p.IsTrail) {i : ℕ} (hi : i < p.length) :
    (markedAt p A i ↔ markedAt p A 0) ↔ i % 2 = 0 := by
  classical
  induction i with
  | zero => simp
  | succ i ih =>
    have hh := ih (by omega : i < p.length)
    have nx := next_opposite alt p ht hi
    by_cases ci : markedAt p A i <;> by_cases c0 : markedAt p A 0 <;>
      simp_all <;> omega

/-- An alternating simple cycle has even length, including when written
from an arbitrary starting vertex. -/
theorem cycle_even (alt : G.IsAlternating A) {a : V} (p : G.Walk a a) (hc : p.IsCycle) :
    Even p.length := by
  have hlen := hc.three_le_length
  have lastBound : p.length-1 < p.length := by omega
  have addLast : p.length-1+1 = p.length := by omega
  have firstEdge : G.Adj a (p.getVert 1) := by
    simpa using (p.adj_getVert_succ (by omega : 0 < p.length))
  have lastEdge : G.Adj (p.getVert (p.length-1)) a := by
    simpa only [addLast, Walk.getVert_length] using p.adj_getVert_succ lastBound
  have hne : p.getVert 1 ≠ p.getVert (p.length - 1) := by
    intro hEq
    have idx := hc.getVert_injOn (by change 1 ≤ 1 ∧ 1 ≤ p.length; omega)
      (by change 1 ≤ p.length-1 ∧ p.length-1 ≤ p.length; omega) hEq
    omega
  have h := alt hne firstEdge lastEdge.symm
  have opposite : markedAt p A 0 ↔ ¬markedAt p A (p.length-1) := by
    simpa only [markedAt, Walk.getVert_zero, zero_add, addLast, Walk.getVert_length]
      using h.trans (not_congr (A.adj_comm _ _))
  have hpar := parity_from_start alt p hc.isTrail lastBound
  have oddLast : (p.length-1) % 2 ≠ 0 := by
    intro he
    have hs := hpar.mpr he
    tauto
  exact ⟨p.length/2, by omega⟩

variable {n : ℕ}

theorem component_alternates {M P : Finset (Edge n)} (hM : IsMatching M) (hP : IsMatching P)
    (c : (differenceGraph M P).ConnectedComponent) :
    c.toSimpleGraph.IsAlternating ((graphOf (M \ P)).comap (fun x : c => x.val)) :=
  fun _ _ _ hne h₁ h₂ => matching_difference_alternates hM hP (fun h => hne (Subtype.ext h)) h₁ h₂

/-- Every component of two actual matchings is an ordered alternating
simple path or an ordered alternating simple even cycle, with exact edge
coverage. Color at every edge index is provided by `parity_from_start`. -/
theorem ordered_path_or_even_cycle {M P : Finset (Edge n)} (hM : IsMatching M)
    (hP : IsMatching P) (c : (differenceGraph M P).ConnectedComponent) :
    (∃ (a b : c) (p : c.toSimpleGraph.Walk a b), p.IsPath ∧ (∀ v, v ∈ p.support) ∧
      ∀ x y, c.toSimpleGraph.Adj x y ↔ s(x,y) ∈ p.edges) ∨
    (∃ (a : c) (p : c.toSimpleGraph.Walk a a), p.IsCycle ∧ Even p.length ∧
      (∀ v, v ∈ p.support) ∧ ∀ x y, c.toSimpleGraph.Adj x y ↔ s(x,y) ∈ p.edges) := by
  rcases matching_component_order hM hP c with path | ⟨a,p,cycle,spans,edges⟩
  · exact .inl path
  · exact .inr ⟨a,p,cycle,cycle_even (component_alternates hM hP c) p cycle,spans,edges⟩

end MatchingPTAS.Improvement
