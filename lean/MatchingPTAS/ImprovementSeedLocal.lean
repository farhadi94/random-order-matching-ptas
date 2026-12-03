import MatchingPTAS.ImprovementSeedRound

/-! # A bounded neighborhood computation of one local matching update -/
noncomputable section
namespace MatchingPTAS.Improvement
variable {n : ℕ}

/-- Explore one graph edge from every vertex reached so far. -/
def growOne (E : Finset (Edge n)) (s : Finset (Fin n)) :=
  s.biUnion (closedNeighborhood E)

def explored (E : Finset (Edge n)) (v : Fin n) : ℕ → Finset (Fin n)
  | 0 => {v}
  | t+1 => growOne E (explored E v t)

theorem growOne_extensive (E : Finset (Edge n)) (s : Finset (Fin n)) : s ⊆ growOne E s :=
  fun u hu => Finset.mem_biUnion.mpr ⟨u,hu,mem_closedNeighborhood.mpr (.inl rfl)⟩

theorem explored_bounds (E : Finset (Edge n)) (v : Fin n) (t : ℕ) :
    v ∈ explored E v t ∧ explored E v t ⊆ vertexClass E v := by
  induction t with
  | zero => exact ⟨Finset.mem_singleton_self _,Finset.singleton_subset_iff.mpr (mem_vertexClass.mpr rfl)⟩
  | succ t ih =>
    refine ⟨growOne_extensive E _ ih.1,?_⟩
    intro u hu
    obtain ⟨x,hx,hn⟩ := Finset.mem_biUnion.mp hu
    rcases mem_closedNeighborhood.mp hn with rfl | adj
    · exact ih.2 hx
    · apply mem_vertexClass.mpr
      exact (Quot.sound adj).symm.trans (mem_vertexClass.mp (ih.2 hx))

/-- After t rounds of exploration the component is either fully determined
or at least t+1 vertices have already been seen. -/
theorem explored_dichotomy (E : Finset (Edge n)) (v : Fin n) (t : ℕ) :
    explored E v t = vertexClass E v ∨ t+1 ≤ (explored E v t).card := by
  induction t with
  | zero => right; simp [explored]
  | succ t ih =>
    let s := explored E v t
    have incl := growOne_extensive E s
    have bound := (explored_bounds E v (t+1)).2
    by_cases fixed : growOne E s = s
    · left
      have closed : ∀ e ∈ E, e.lo ∈ s ↔ e.hi ∈ s := by
        intro e he
        have next {x y} (hx : x ∈ s) (hadj : adjacency E x y) : y ∈ s :=
          fixed ▸ Finset.mem_biUnion.mpr ⟨x,hx,mem_closedNeighborhood.mpr (.inr hadj)⟩
        exact ⟨fun h => next h ⟨e,he,.inl rfl,.inr rfl⟩,fun h => next h ⟨e,he,.inr rfl,.inl rfl⟩⟩
      exact Finset.Subset.antisymm bound ((vertexClass_sub_of_closed closed (explored_bounds E v t).1).trans incl)
    · have small : s.card < (growOne E s).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl,Ne.symm fixed⟩)
      rcases ih with done | num
      · have hs : s = vertexClass E v := done
        have hb : growOne E s ⊆ s := fun x hx => (show x ∈ vertexClass E v from bound hx) |> fun h => (hs ▸ h : x ∈ s)
        exact (fixed (Finset.Subset.antisymm hb incl)).elim
      · right; change t+1+1 ≤ (growOne E s).card
        exact Nat.succ_le_of_lt (lt_of_le_of_lt num small)

def ready (M : Finset (Edge n)) (L : ℕ) (selected s : Finset (Fin n)) : Prop :=
  s.card ≤ L ∧ s ⊆ selected ∧ (∀ f ∈ M, f.lo ∈ s ↔ f.hi ∈ s)

noncomputable def edgeChoice (B M : Finset (Edge n)) (w : Edge n → ℕ) (e : Edge n)
    (L : ℕ) (selected s : Finset (Fin n)) : Prop := by
  classical
  exact if ready M L selected s then e ∈ localBest B w s else e ∈ M

/-- For a queried edge, the only possible replacement is the optimum of
the eligible component containing its first endpoint. The capped exploration
rejects a large component without traversing it. -/
theorem seedRound_edge_local (B M : Finset (Edge n)) (w : Edge n → ℕ) (z : Fin n → Bool)
    (L : ℕ) (e : Edge n) :
    let selected := Finset.univ.filter (fun v => z v = true)
    let E := inducedEdges B selected
    e ∈ seedRound B M w L z ↔ edgeChoice B M w e L selected (explored E e.lo L) := by
  classical
  let selected := Finset.univ.filter (fun v => z v = true)
  let E := inducedEdges B selected
  let s := explored E e.lo L
  let C := vertexClass E e.lo
  let cells := selectedCells B M z L
  have own (t : Finset (Fin n)) (ht : t ∈ cells) (hv : e.lo ∈ t) : t = C := by
    obtain ⟨v,_,htv⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    rw [← htv] at hv ⊢
    exact (vertexClass_eq_of_mem hv).symm
  have cin : C ∈ cells ↔ ready M L selected C := by
    constructor
    · intro h
      obtain ⟨se,si,cl⟩ := (Finset.mem_filter.mp h).2
      exact ⟨si,se,cl⟩
    · rintro ⟨si,se,cl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e.lo,Finset.mem_univ _,rfl⟩,se,si,cl⟩
  have hin : e.lo ∈ cells.biUnion id ↔ C ∈ cells := by
    constructor
    · intro h; obtain ⟨t,ht,hv⟩ := Finset.mem_biUnion.mp h
      rw [← own t ht hv]; exact ht
    · intro h; exact Finset.mem_biUnion.mpr ⟨C,h,mem_vertexClass.mpr rfl⟩
  have best : e ∈ cells.biUnion (localBest B w) ↔ C ∈ cells ∧ e ∈ localBest B w C := by
    constructor
    · rintro h; obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp h
      have hv := (Finset.mem_filter.mp ((localBest_spec B w t).1.1 he)).2.1
      rw [← own t ht hv]; exact ⟨ht,he⟩
    · rintro ⟨ht,he⟩; exact Finset.mem_biUnion.mpr ⟨C,ht,he⟩
  dsimp only
  unfold seedRound replaceCells
  rw [Finset.mem_union,Finset.mem_filter]
  change (e ∈ M ∧ e.lo ∉ cells.biUnion id ∨ e ∈ cells.biUnion (localBest B w)) ↔ edgeChoice B M w e L selected s
  rw [hin,best,cin]
  by_cases hs : s.card ≤ L
  · have eq : s = C := (explored_dichotomy E e.lo L).resolve_right (by change ¬ L+1 ≤ s.card; omega)
    rw [eq]; unfold edgeChoice
    by_cases h : ready M L selected C <;> simp [h]
  · have hc : ¬ C.card ≤ L := fun h => hs ((Finset.card_le_card (explored_bounds E e.lo L).2).trans h)
    have hnr : ¬ready M L selected C := fun h => hc h.1
    have hns : ¬ready M L selected s := fun h => hs h.1
    simp [edgeChoice,hnr,hns]

end MatchingPTAS.Improvement
