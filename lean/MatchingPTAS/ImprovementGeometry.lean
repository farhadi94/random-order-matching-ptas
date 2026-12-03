import MatchingPTAS.Model
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Ordering the edges in a degree-two component

Take a longest simple path. Its endpoints have no neighbors outside it,
and every internal vertex uses both available neighbors. In a connected
graph this exhausts the vertices. The only possible missing edge closes
the path into a cycle.
-/
namespace MatchingPTAS.Improvement
open SimpleGraph
open scoped Sym2
variable {V : Type*} [Finite V] {G : SimpleGraph V}

theorem internal_uses_every_edge (degree : ∀ v, (G.neighborSet v).ncard ≤ 2)
    {a b x y : V} {p : G.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support)
    (ha : x ≠ a) (hb : x ≠ b) (hxy : G.Adj x y) : p.toSubgraph.Adj x y := by
  obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have h0 : i ≠ 0 := by intro h; exact ha (hi.symm.trans ((hp.getVert_eq_start_iff hle).2 h))
  have hlt : i < p.length := by
    have hne : i ≠ p.length := by
      intro h; exact hb (hi.symm.trans ((hp.getVert_eq_end_iff hle).2 h))
    omega
  have hc := hp.ncard_neighborSet_toSubgraph_internal_eq_two h0 hlt
  rw [hi] at hc
  have eq : p.toSubgraph.neighborSet x = G.neighborSet x :=
    Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x) (hc ▸ degree x)
  exact (show y ∈ p.toSubgraph.neighborSet x from eq ▸ (show y ∈ G.neighborSet x from hxy))

omit [Finite V] in
theorem longest_endpoint (p : G.Walk a b) (hp : p.IsPath)
    (maximum : ∀ u v (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    {x : V} (h : G.Adj a x) : x ∈ p.support := by
  by_contra hn
  have path : (p.cons h.symm).IsPath := (Walk.cons_isPath_iff ..).mpr ⟨hp, hn⟩
  have hs := maximum _ _ _ path
  simp at hs

/-- A connected finite graph of maximum degree two has a spanning ordered
path and no edges other than that path and the possible edge between its
endpoints. This also covers an isolated one-vertex component. -/
theorem spanning_path_with_closing_edge (connected : G.Connected)
    (degree : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ (∀ v, v ∈ p.support) ∧
      ∀ x y, G.Adj x y → p.toSubgraph.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  classical
  let := connected.nonempty
  obtain ⟨a, b, p, hp, maximum⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have atLeft {y} (hadj : G.Adj a y) := longest_endpoint p hp maximum hadj
  have atRight {y} (hadj : G.Adj b y) : y ∈ p.support := by
    have h := longest_endpoint p.reverse hp.reverse (by simpa using maximum) hadj
    simpa using h
  have closed {x y} (hx : x ∈ p.support) (hxy : G.Adj x y) : y ∈ p.support := by
    by_cases ha : x = a
    · exact atLeft (ha ▸ hxy)
    by_cases hb : x = b
    · exact atRight (hb ▸ hxy)
    exact p.mem_verts_toSubgraph.mp
      (p.toSubgraph.edge_vert (internal_uses_every_edge degree hp hx ha hb hxy).symm)
  have propagate {u v} (q : G.Walk u v) : u ∈ p.support → v ∈ p.support := by
    induction q with
    | nil => exact id
    | cons h q ih => exact fun hstart => ih (closed hstart h)
  have spans (v : V) : v ∈ p.support := propagate (connected a v).some p.start_mem_support
  refine ⟨a,b,p,hp,spans, ?_⟩
  intro x y hxy
  by_cases whole : p.toSubgraph.Adj x y
  · exact .inl whole
  have ends {u v} (h : G.Adj u v) (hnot : ¬p.toSubgraph.Adj u v) : u = a ∨ u = b := by
    by_contra! hbad
    exact hnot (internal_uses_every_edge degree hp (spans u) hbad.1 hbad.2 h)
  have hx := ends hxy whole
  have hy := ends hxy.symm (fun h => whole h.symm)
  have hn := hxy.ne
  grind

/-- Every connected component of maximum degree two is either exactly the
ordered edges of a path or exactly the ordered edges of a simple cycle. -/
theorem connected_path_or_cycle (connected : G.Connected)
    (degree : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    (∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ (∀ v, v ∈ p.support) ∧
      ∀ x y, G.Adj x y ↔ s(x,y) ∈ p.edges) ∨
    (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ (∀ v, v ∈ p.support) ∧
      ∀ x y, G.Adj x y ↔ s(x,y) ∈ p.edges) := by
  classical
  obtain ⟨a,b,p,hp,spans,covers⟩ := spanning_path_with_closing_edge connected degree
  by_cases closing : G.Adj b a ∧ ¬p.toSubgraph.Adj b a
  · let q := p.cons closing.1
    refine .inr ⟨b, q, (Walk.cons_isCycle_iff ..).mpr ⟨hp, ?_⟩, ?_, ?_⟩
    · exact fun h => closing.2 (Walk.adj_toSubgraph_iff_mem_edges.mpr h)
    · intro v; simp [q, spans v]
    · intro x y
      constructor
      · intro hxy
        rcases covers x y hxy with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · simp [q, Walk.adj_toSubgraph_iff_mem_edges.mp h]
        · simp [q, Sym2.eq_swap]
        · simp [q]
      · exact fun h => (Walk.adj_toSubgraph_iff_mem_edges.mpr h).adj_sub
  · refine .inl ⟨a,b,p,hp,spans, ?_⟩
    intro x y
    constructor
    · intro hxy
      apply Walk.adj_toSubgraph_iff_mem_edges.mp
      rcases covers x y hxy with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h
      · exact (Classical.byContradiction (fun hn => closing ⟨hxy.symm, hn⟩)).symm
      · exact Classical.byContradiction (fun hn => closing ⟨hxy, hn⟩)
    · exact fun h => (Walk.adj_toSubgraph_iff_mem_edges.mpr h).adj_sub

section Matchings

variable {n : ℕ}

/-- The genuine loopless simple graph represented by canonical edge labels. -/
def graphOf (E : Finset (Edge n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ e ∈ E, e.Incident x ∧ e.Incident y
  symm.symm _ _ := fun ⟨hne, e, he, hx, hy⟩ => ⟨hne.symm, e, he, hy, hx⟩
  loopless.irrefl _ h := h.1 rfl

theorem matching_neighbors_unique {E : Finset (Edge n)} (hE : IsMatching E)
    {x y z : Fin n} (hy : (graphOf E).Adj x y) (hz : (graphOf E).Adj x z) : y = z := by
  obtain ⟨hxy,e,he,hxe,hye⟩ := hy
  obtain ⟨hxz,f,hf,hxf,hzf⟩ := hz
  have h := hE x e he f hf hxe hxf
  subst f
  rcases hxe with h | h <;> rcases hye with h' | h' <;> rcases hzf with h'' | h'' <;> grind

theorem graphOf_mono {A B : Finset (Edge n)} (h : A ⊆ B) : graphOf A ≤ graphOf B :=
  fun _ _ ⟨hne, e, he, hx, hy⟩ => ⟨hne, e, h he, hx, hy⟩

/-- Work in the true symmetric difference, so shared matching edges play
no role in either orientation of the alternating walks. -/
def differenceGraph (M P : Finset (Edge n)) :=
  graphOf (M \ P) ⊔ graphOf (P \ M)

theorem degree_le_two_of_matchings {M P : Finset (Edge n)}
    (hM : IsMatching M) (hP : IsMatching P) (x : Fin n) :
    ((differenceGraph M P).neighborSet x).ncard ≤ 2 := by
  have md (E : Finset (Edge n)) (hE : IsMatching E) :
      ((graphOf E).neighborSet x).ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr (fun _ hy _ hz => matching_neighbors_unique hE hy hz)
  have hm := md (M \ P) (hM.mono Finset.sdiff_subset)
  have hp := md (P \ M) (hP.mono Finset.sdiff_subset)
  have hu := Set.ncard_union_le ((graphOf (M \ P)).neighborSet x) ((graphOf (P \ M)).neighborSet x)
  change (((graphOf (M \ P)).neighborSet x) ∪ ((graphOf (P \ M)).neighborSet x)).ncard ≤ 2
  omega

theorem matching_difference_alternates {M P : Finset (Edge n)}
    (hM : IsMatching M) (hP : IsMatching P) :
    (differenceGraph M P).IsAlternating (graphOf (M \ P)) := by
  intro v w u hne hw hu
  change (graphOf (M \ P)).Adj v w ∨ (graphOf (P \ M)).Adj v w at hw
  change (graphOf (M \ P)).Adj v u ∨ (graphOf (P \ M)).Adj v u at hu
  constructor
  · exact fun hw' hu' => hne (matching_neighbors_unique (hM.mono Finset.sdiff_subset) hw' hu')
  · intro hnu
    exact hw.resolve_right (fun hpw => hne
      (matching_neighbors_unique (hP.mono Finset.sdiff_subset) hpw (hu.resolve_left hnu)))

/-- A path or cycle covers exactly one component of the actual symmetric
difference. Its ordered edges alternate between the matchings by
`matching_difference_alternates`, including across the cyclic origin. -/
theorem matching_component_order {M P : Finset (Edge n)} (hM : IsMatching M)
    (hP : IsMatching P) (c : (differenceGraph M P).ConnectedComponent) :
    (∃ (a b : c) (p : c.toSimpleGraph.Walk a b), p.IsPath ∧ (∀ v, v ∈ p.support) ∧
      ∀ x y, c.toSimpleGraph.Adj x y ↔ s(x,y) ∈ p.edges) ∨
    (∃ (a : c) (p : c.toSimpleGraph.Walk a a), p.IsCycle ∧ (∀ v, v ∈ p.support) ∧
      ∀ x y, c.toSimpleGraph.Adj x y ↔ s(x,y) ∈ p.edges) := by
  apply connected_path_or_cycle c.connected_toSimpleGraph
  intro v
  calc
    (c.toSimpleGraph.neighborSet v).ncard =
        (Subtype.val '' c.toSimpleGraph.neighborSet v).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ((differenceGraph M P).neighborSet v.val).ncard :=
      Set.ncard_le_ncard (by rintro _ ⟨u, hu, rfl⟩; exact c.toSimpleGraph_hom.map_rel hu)
    _ ≤ 2 := degree_le_two_of_matchings hM hP _

end Matchings

end MatchingPTAS.Improvement
