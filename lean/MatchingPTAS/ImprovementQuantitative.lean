import MatchingPTAS.ImprovementExchange
import MatchingPTAS.ImprovementSeparator

/-! # Cutting only comparison edges, preserving the current matching

Carve the union of the current and comparison matching on its incident
vertices. At deleted vertices remove only comparison edges. Restoring the
current matching can add only the unique current mate of a vertex of a
surviving piece. It therefore increases its vertex bound by at most twofold.
-/
namespace MatchingPTAS.Improvement
open SimpleGraph
variable {n : ℕ}

def incidentSet (E : Finset (Edge n)) : Finset (Fin n) :=
  E.image Edge.lo ∪ E.image Edge.hi

private theorem endpoint_mem {E : Finset (Edge n)} {e : Edge n} (he : e ∈ E) :
    e.lo ∈ incidentSet E ∧ e.hi ∈ incidentSet E :=
  ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
   Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩

theorem incidentSet_card (E : Finset (Edge n)) : (incidentSet E).card ≤ 2 * E.card := by
  calc
    _ ≤ (E.image Edge.lo).card + (E.image Edge.hi).card := Finset.card_union_le _ _
    _ ≤ E.card + E.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by omega

private theorem edge_adj {E : Finset (Edge n)} {e : Edge n} (he : e ∈ E) :
    (graphOf E).Adj e.lo e.hi :=
  ⟨Fin.ne_of_lt e.lt, e, he, Or.inl rfl, Or.inr rfl⟩

private theorem graph_union (M P : Finset (Edge n)) : graphOf (M ∪ P) = graphOf M ⊔ graphOf P := by
  ext v u
  change (_ ∧ ∃ e ∈ M ∪ P, _) ↔ (_ ∧ ∃ e ∈ M, _) ∨ (_ ∧ ∃ e ∈ P, _)
  simp only [Finset.mem_union]
  aesop

theorem union_degree {M P : Finset (Edge n)} (hm : IsMatching M) (hp : IsMatching P) (v : Fin n) :
    ((graphOf (M ∪ P)).neighborSet v).ncard ≤ 2 := by
  have bd (E : Finset (Edge n)) (h : IsMatching E) : ((graphOf E).neighborSet v).ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr (fun _ hy _ hz => matching_neighbors_unique h hy hz)
  rw [graph_union]
  change (((graphOf M).neighborSet v) ∪ ((graphOf P).neighborSet v)).ncard ≤ 2
  exact (Set.ncard_union_le ..).trans (Nat.add_le_add (bd M hm) (bd P hp))

def away (D : Finset (Fin n)) (P : Finset (Edge n)) :=
  P.filter (fun e => e.lo ∉ D ∧ e.hi ∉ D)

theorem lost_edges_le {P : Finset (Edge n)} (hp : IsMatching P) (D : Finset (Fin n)) :
    (P \ away D P).card ≤ D.card := by
  classical
  let vertex (e : Edge n) := if e.lo ∈ D then e.lo else e.hi
  have chosen {e : Edge n} (he : e ∈ P \ away D P) : vertex e ∈ D ∧ e.Incident (vertex e) := by
    obtain ⟨hep,hen⟩ := Finset.mem_sdiff.mp he
    by_cases h : e.lo ∈ D
    · simp [vertex, h, Edge.Incident]
    · have hh : e.hi ∈ D := by
        by_contra hn
        exact hen (Finset.mem_filter.mpr ⟨hep, h, hn⟩)
      simp [vertex, h, hh, Edge.Incident]
  apply Finset.card_le_card_of_injOn vertex (fun _ he => (chosen he).1)
  intro e he f hf h
  exact hp (vertex e) e (Finset.mem_sdiff.mp he).1 f (Finset.mem_sdiff.mp hf).1
    (chosen he).2 (h ▸ (chosen hf).2)

noncomputable def vertexClass (E : Finset (Edge n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => componentKey E u = componentKey E v)

theorem mem_vertexClass {E : Finset (Edge n)} {u v : Fin n} :
    u ∈ vertexClass E v ↔ componentKey E u = componentKey E v := by
  classical
  simp [vertexClass]

theorem vertexClass_closed (E : Finset (Edge n)) : Closed (vertexClass E) E := by
  intro e he
  ext v
  simp only [mem_vertexClass, componentKey_closed E e he]

theorem vertexClass_eq_of_mem {E : Finset (Edge n)} {u v : Fin n} (h : u ∈ vertexClass E v) :
    vertexClass E u = vertexClass E v := by
  ext z; simp only [mem_vertexClass, mem_vertexClass.mp h]

/-- A closed predicate is constant across the entire connected component. -/
theorem vertexClass_sub_of_closed {E : Finset (Edge n)} {b : Finset (Fin n)}
    (stable : ∀ e ∈ E, e.lo ∈ b ↔ e.hi ∈ b) {u : Fin n} (hu : u ∈ b) :
    vertexClass E u ⊆ b := by
  let pred : Quot (adjacency E) → Prop := Quot.lift (fun v => v ∈ b) (by
    rintro x y ⟨e,he,hx,hy⟩
    have h := stable e he
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact propext (by tauto))
  intro v hv
  have eq := congrArg pred (mem_vertexClass.mp hv)
  change (v ∈ b) = (u ∈ b) at eq
  exact eq.mpr hu

private noncomputable def enlarge (M : Finset (Edge n)) (b : Finset (Fin n)) := by
  classical
  exact b ∪ b.biUnion (fun x => ((graphOf M).neighborSet x).toFinset)

private theorem enlarged_iff {M : Finset (Edge n)} {b : Finset (Fin n)} {x : Fin n} :
    x ∈ enlarge M b ↔ x ∈ b ∨ ∃ v ∈ b, (graphOf M).Adj v x := by
  classical
  simp [enlarge, SimpleGraph.mem_neighborSet]

private theorem enlarged_card {M : Finset (Edge n)} (hM : IsMatching M) (b : Finset (Fin n)) :
    (enlarge M b).card ≤ 2 * b.card := by
  classical
  have bd (v : Fin n) : ((graphOf M).neighborSet v).toFinset.card ≤ 1 := by
    rw [← Set.ncard_eq_toFinset_card']
    exact Set.ncard_le_one_iff_subsingleton.mpr (fun _ hy _ hz => matching_neighbors_unique hM hy hz)
  calc
    _ ≤ b.card + (b.biUnion fun x => ((graphOf M).neighborSet x).toFinset).card :=
      Finset.card_union_le _ _
    _ ≤ b.card + ∑ x ∈ b, ((graphOf M).neighborSet x).toFinset.card :=
      Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ b.card + ∑ _x ∈ b, 1 := Nat.add_le_add_left (Finset.sum_le_sum fun x _ => bd x) _
    _ = _ := by simp; omega

private theorem enlarged_closed {M P : Finset (Edge n)} (hm : IsMatching M)
    {s d b : Finset (Fin n)} (ends : incidentSet (M ∪ P) ⊆ s)
    (iso : IsolatedIn (graphOf (M ∪ P)) b (s \ d)) :
    ∀ e ∈ M ∪ away d P, e.lo ∈ enlarge M b ↔ e.hi ∈ enlarge M b := by
  have mmono : graphOf M ≤ graphOf (M ∪ P) := graphOf_mono Finset.subset_union_left
  have closeM {x y} (g : (graphOf M).Adj x y) (hx : x ∈ enlarge M b) : y ∈ enlarge M b := by
    rcases enlarged_iff.mp hx with hx | ⟨v,hv,hvx⟩
    · exact enlarged_iff.mpr (.inr ⟨x,hx,g⟩)
    · have heq := matching_neighbors_unique hm hvx.symm g
      exact enlarged_iff.mpr (.inl (heq ▸ hv))
  have oldBlock {x} (hx : x ∈ enlarge M b) (hx' : x ∈ s \ d) : x ∈ b := by
    rcases enlarged_iff.mp hx with hx | ⟨v,hv,g⟩
    · exact hx
    · exact iso v hv x hx' (mmono g)
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · exact ⟨closeM (edge_adj he),closeM (edge_adj he).symm⟩
  · obtain ⟨hep,hl,hh⟩ := Finset.mem_filter.mp he
    have hu : e ∈ M ∪ P := Finset.mem_union_right _ hep
    have hend := endpoint_mem hu
    have el : e.lo ∈ s \ d := Finset.mem_sdiff.mpr ⟨ends hend.1,hl⟩
    have er : e.hi ∈ s \ d := Finset.mem_sdiff.mpr ⟨ends hend.2,hh⟩
    exact ⟨fun h => enlarged_iff.mpr (.inl (iso _ (oldBlock h el) _ er (edge_adj hu))),
           fun h => enlarged_iff.mpr (.inl (iso _ (oldBlock h er) _ el (edge_adj hu).symm))⟩

/-- Construct surviving comparison edges with a global count budget and
bounded physical support for every component containing a comparison edge. -/
theorem comparison_cut {M P : Finset (Edge n)} (hm : IsMatching M) (hp : IsMatching P)
    (k : ℕ) (hk : 0 < k) :
    ∃ K ⊆ P, k * (P \ K).card ≤ 8 * (M.card + P.card) ∧
       ∀ e ∈ K, (vertexClass (M ∪ K) e.lo).card ≤ 2 * k := by
  classical
  let s := incidentSet (M ∪ P)
  obtain ⟨d,hd,cost,small⟩ := small_pieces _ k hk (union_degree hm hp) s
  have size : s.card ≤ 2 * (M.card + P.card) :=
    (incidentSet_card _).trans (Nat.mul_le_mul_left _ (Finset.card_union_le _ _))
  refine ⟨away d P, Finset.filter_subset .., ?_, ?_⟩
  · have h := Nat.mul_le_mul_left k (lost_edges_le hp d)
    omega
  · intro e he
    obtain ⟨hep,hl,_⟩ := Finset.mem_filter.mp he
    have hend := endpoint_mem (Finset.mem_union_right M hep)
    obtain ⟨b,_,hb,bc,iso⟩ := small e.lo (Finset.mem_sdiff.mpr ⟨hend.1,hl⟩)
    have closed := enlarged_closed hm (s := s) (d := d) (b := b) (fun _ h => h) iso
    have sub := vertexClass_sub_of_closed closed (enlarged_iff.mpr (.inl hb))
    calc
      _ ≤ (enlarge M b).card := Finset.card_le_card sub
      _ ≤ 2 * b.card := enlarged_card hm b
      _ ≤ _ := Nat.mul_le_mul_left _ bc

end MatchingPTAS.Improvement
