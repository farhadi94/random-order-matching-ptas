import MatchingPTAS.ResourceLocalOpt
import MatchingPTAS.ImprovementTheorem
import MatchingPTAS.ImprovementIsolation

/-! # The simultaneous local matching update for a fixed vertex coloring -/
namespace MatchingPTAS.Improvement
variable {n : ℕ}

def inducedEdges (E : Finset (Edge n)) (s : Finset (Fin n)) :=
  E.filter fun e => e.lo ∈ s ∧ e.hi ∈ s

noncomputable def selectedCells (B M : Finset (Edge n)) (z : Fin n → Bool) (L : ℕ) :
    Finset (Finset (Fin n)) := by
  classical
  let selected := Finset.univ.filter (fun v => z v = true)
  let parts := Finset.univ.image (vertexClass (inducedEdges B selected))
  exact parts.filter fun s => s ⊆ selected ∧ s.card ≤ L ∧ ∀ e ∈ M, e.lo ∈ s ↔ e.hi ∈ s

noncomputable abbrev regionReads (B : Finset (Edge n)) (s : Finset (Fin n)) :=
  footprint (closedNeighborhood B) id s

def passes (B : Finset (Edge n)) (z : Fin n → Bool) (s : Finset (Fin n)) : Prop :=
  ∀ v ∈ regionReads B s, z v = decide (v ∈ s)

private theorem class_stable (E : Finset (Edge n)) (v : Fin n) :
    ∀ e ∈ E, e.lo ∈ vertexClass E v ↔ e.hi ∈ vertexClass E v := by
  intro e he; simp only [mem_vertexClass, componentKey_closed E e he]

/-- Prescribing the colors of a connected improvement and its boundary makes it
one whole eligible component of the selected graph. -/
theorem passes_mem_selectedCells (B M P : Finset (Edge n)) (w : Edge n → ℕ)
    (bm : M ⊆ B) (bp : P ⊆ B) (z : Fin n → Bool) (L : ℕ) (s : Finset (Fin n))
    (size : s.card ≤ L) (gain : LocalGain M P w s) (ord : OrderedGain M P w s)
    (h : passes B z s) : s ∈ selectedCells B M z L := by
  classical
  obtain ⟨K, hK, v, hv, _⟩ := ord
  let selected := Finset.univ.filter (fun v => z v = true)
  let E := inducedEdges B selected
  have sub : s ⊆ selected := by
    intro u hu
    have hr : u ∈ regionReads B s := Finset.mem_biUnion.mpr ⟨u,hu,mem_closedNeighborhood.mpr (.inl rfl)⟩
    simpa [selected, hu] using h u hr
  have cross {u t : Fin n} (hu : u ∈ s) (adj : adjacency B u t) (ht : t ∈ selected) : t ∈ s := by
    have hr : t ∈ regionReads B s := Finset.mem_biUnion.mpr ⟨u,hu,mem_closedNeighborhood.mpr (.inr adj)⟩
    have hz := h t hr
    have ht' : z t = true := (Finset.mem_filter.mp ht).2
    simpa [ht'] using hz.symm
  have vmem : v ∈ s := hv ▸ mem_vertexClass.mpr rfl
  have stab : ∀ e ∈ E, e.lo ∈ s ↔ e.hi ∈ s := by
    intro e he
    obtain ⟨heb, hlo, hhi⟩ := Finset.mem_filter.mp he
    exact ⟨fun hl => cross hl ⟨e,heb,.inl rfl,.inr rfl⟩ hhi,
      fun hh => cross hh ⟨e,heb,.inr rfl,.inl rfl⟩ hlo⟩
  have ce : vertexClass E v = s := by
    apply Finset.Subset.antisymm (vertexClass_sub_of_closed stab vmem)
    let both := s ∩ vertexClass E v
    have stable : ∀ e ∈ M ∪ K, e.lo ∈ both ↔ e.hi ∈ both := by
      intro e he
      have hs : e.lo ∈ s ↔ e.hi ∈ s := hv ▸ class_stable _ v e he
      have hb : e ∈ B := (Finset.union_subset bm (hK.trans bp)) he
      simp only [both, Finset.mem_inter]
      by_cases hsi : e.lo ∈ s
      · have hi := hs.mp hsi
        have he' : e ∈ E := Finset.mem_filter.mpr ⟨hb,sub hsi,sub hi⟩
        simp [hsi,hi,class_stable E v e he']
      · have hni : e.hi ∉ s := fun hi => hsi (hs.mpr hi)
        simp [hsi,hni]
    have incl := vertexClass_sub_of_closed stable (Finset.mem_inter.mpr ⟨vmem,(mem_vertexClass (E:=E)).mpr rfl⟩)
    rw [hv] at incl
    exact fun u hu => (Finset.mem_inter.mp (incl hu)).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v,Finset.mem_univ _,ce⟩,sub,size,gain.1⟩

theorem selectedCells_separated (B M : Finset (Edge n)) (z : Fin n → Bool) (L : ℕ) :
    Separated (selectedCells B M z L) id := by
  classical
  intro s hs t ht hne
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
  exact Finset.disjoint_left.mpr fun _ hv hu => hne ((vertexClass_eq_of_mem hv).symm.trans (vertexClass_eq_of_mem hu))

/-- Fixed tie breaking can depend on the labeled induced subgraph and its weights. -/
noncomputable def localBest (B : Finset (Edge n)) (w : Edge n → ℕ) (s : Finset (Fin n)) :=
  Resources.localOpt (inducedEdges B s) w

theorem localBest_spec (B : Finset (Edge n)) (w : Edge n → ℕ) (s : Finset (Fin n)) :
    Feasible (inducedEdges B s) (localBest B w s) ∧
    ∀ N, Feasible (inducedEdges B s) N → value w N ≤ value w (localBest B w s) :=
  Resources.localOpt_spec (inducedEdges B s) w

private theorem induced_split (B : Finset (Edge n)) (s : Finset (Fin n)) (w : Edge n → ℕ) :
    value w B = value w (inducedEdges B s) +
      value w (B.filter (fun e => ¬(e.lo ∈ s ∧ e.hi ∈ s))) := by
  classical
  exact (Finset.sum_filter_add_sum_filter_not B (fun e => e.lo ∈ s ∧ e.hi ∈ s) w).symm

theorem localBest_strict {B M P : Finset (Edge n)} (w : Edge n → ℕ) (s : Finset (Fin n))
    (bm : M ⊆ B) (bp : P ⊆ B) (gain : LocalGain M P w s) :
    value w (inducedEdges M s) + 1 ≤ value w (localBest B w s) := by
  classical
  obtain ⟨_,N,hm,hg,added,removed⟩ := gain
  have nB : N ⊆ B := by
    intro e he
    by_cases old : e ∈ M
    · exact bm old
    · exact bp (added e (Finset.mem_sdiff.mpr ⟨he,old⟩)).1
  have agree :
      (M.filter (fun e => ¬(e.lo ∈ s ∧ e.hi ∈ s))) =
        N.filter (fun e => ¬(e.lo ∈ s ∧ e.hi ∈ s)) := by
    ext e; simp only [Finset.mem_filter]; constructor
    · rintro ⟨he,ho⟩
      exact ⟨by by_contra hn; exact ho (removed e (Finset.mem_sdiff.mpr ⟨he,hn⟩)),ho⟩
    · rintro ⟨he,ho⟩
      exact ⟨by by_contra hn; exact ho (added e (Finset.mem_sdiff.mpr ⟨he,hn⟩)).2,ho⟩
  have h1 := induced_split M s w
  have h2 := induced_split N s w
  rw [agree] at h1
  have hopt := (localBest_spec B w s).2 (inducedEdges N s)
    ⟨Finset.filter_subset_filter _ nB,hm.mono (Finset.filter_subset ..)⟩
  omega


/-- All eligible cells install their own optimal internal matching simultaneously. -/
noncomputable def replaceCells (B M : Finset (Edge n)) (w : Edge n → ℕ)
    (cells : Finset (Finset (Fin n))) : Finset (Edge n) :=
  M.filter (fun e => e.lo ∉ cells.biUnion id) ∪ cells.biUnion (localBest B w)

noncomputable def seedRound (B M : Finset (Edge n)) (w : Edge n → ℕ) (L : ℕ)
    (z : Fin n → Bool) := replaceCells B M w (selectedCells B M z L)

theorem replaceCells_spec (B M : Finset (Edge n)) (w : Edge n → ℕ)
    (cells strict : Finset (Finset (Fin n))) (hM : Feasible B M)
    (sep : Separated cells id)
    (closed : ∀ s ∈ cells, ∀ e ∈ M, e.lo ∈ s ↔ e.hi ∈ s)
    (sub : strict ⊆ cells)
    (improve : ∀ s ∈ strict, value w (inducedEdges M s) + 1 ≤ value w (localBest B w s)) :
    Feasible B (replaceCells B M w cells) ∧
      value w M + strict.card ≤ value w (replaceCells B M w cells) := by
  classical
  let kept := M.filter (fun e => e.lo ∉ cells.biUnion id)
  let best := localBest B w
  have hit {s : Finset (Fin n)} {e : Edge n} (he : e ∈ best s) :
      e ∈ B ∧ e.lo ∈ s ∧ e.hi ∈ s := Finset.mem_filter.mp ((localBest_spec B w s).1.1 he)
  have atCell {s : Finset (Fin n)} {e : Edge n} {v} (he : e ∈ best s) (hv : e.Incident v) : v ∈ s := by
    rcases hv with rfl | rfl; exact (hit he).2.1; exact (hit he).2.2
  have awayCell {s : Finset (Fin n)} (hs : s ∈ cells) {e : Edge n} (he : e ∈ kept)
      {v} (hv : e.Incident v) : v ∉ s := by
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp he
    have h : e.lo ∉ s := fun hl => hn (Finset.mem_biUnion.mpr ⟨s,hs,hl⟩)
    rcases hv with rfl | rfl; exact h; exact fun hi => h ((closed s hs e hm).mpr hi)
  have unionM : IsMatching (cells.biUnion best) := by
    intro v e he f hf hev hfv
    obtain ⟨s,hs,hse⟩ := Finset.mem_biUnion.mp he
    obtain ⟨t,ht,htf⟩ := Finset.mem_biUnion.mp hf
    have eq : s = t := by
      by_contra ne
      exact Finset.disjoint_left.mp (sep s hs t ht ne) (atCell hse hev) (atCell htf hfv)
    subst t; exact (localBest_spec B w s).1.2 v e hse f htf hev hfv
  have cross {e f : Edge n} (he : e ∈ kept) (hf : f ∈ cells.biUnion best) {v} (hev : e.Incident v)
      (hfv : f.Incident v) : False := by
    obtain ⟨s,hs,hsf⟩ := Finset.mem_biUnion.mp hf
    exact awayCell hs he hev (atCell hsf hfv)
  have feasible : Feasible B (replaceCells B M w cells) := by
    constructor
    · intro e he; rcases Finset.mem_union.mp he with he | he
      · exact hM.1 (Finset.mem_filter.mp he).1
      · obtain ⟨_,_,hb⟩ := Finset.mem_biUnion.mp he; exact (hit hb).1
    · intro v e he f hf hev hfv
      rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
      · exact hM.2 v e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hev hfv
      · exact (cross he hf hev hfv).elim
      · exact (cross hf he hfv hev).elim
      · exact unionM v e he f hf hev hfv
  have partition (pieces : Finset (Fin n) → Finset (Edge n))
      (touch : ∀ s e, e ∈ pieces s → e.lo ∈ s) :
      value w (kept ∪ cells.biUnion pieces) = value w kept + ∑ s ∈ cells, value w (pieces s) := by
    have dis : Disjoint kept (cells.biUnion pieces) := by
      apply Finset.disjoint_left.mpr; intro e he hb
      obtain ⟨s,hs,h⟩ := Finset.mem_biUnion.mp hb
      exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨s,hs,touch _ _ h⟩)
    have pair : (cells : Set (Finset (Fin n))).PairwiseDisjoint pieces := by
      intro s hs t ht hne
      exact Finset.disjoint_left.mpr fun e he hf => Finset.disjoint_left.mp (sep s hs t ht hne)
        (touch _ e he) (touch _ e hf)
    unfold value
    rw [Finset.sum_union dis, Finset.sum_biUnion pair]
  have oldEq : kept ∪ cells.biUnion (inducedEdges M) = M := by
    ext e; constructor
    · intro he; rcases Finset.mem_union.mp he with he | he
      · exact (Finset.mem_filter.mp he).1
      · obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp he; exact (Finset.mem_filter.mp h).1
    · intro he; by_cases hs : e.lo ∈ cells.biUnion id
      · obtain ⟨s,hsc,hlo⟩ := Finset.mem_biUnion.mp hs
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨s,hsc,Finset.mem_filter.mpr ⟨he,hlo,(closed s hsc e he).mp hlo⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hs⟩)
  have old := partition (inducedEdges M) (fun _ _ he => (Finset.mem_filter.mp he).2.1)
  rw [oldEq] at old
  have newW := partition best (fun _ _ he => (hit he).2.1)
  have hcount : ∑ s ∈ cells, (if s ∈ strict then 1 else 0) = strict.card := by
    simp [Finset.inter_eq_right.mpr sub]
  have more : (∑ s ∈ cells, value w (inducedEdges M s)) + strict.card ≤ ∑ s ∈ cells, value w (best s) := by
    rw [← hcount, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro s _
    by_cases h : s ∈ strict
    · simpa [h,best] using improve s h
    · simp only [h, if_false, add_zero]
      exact (localBest_spec B w s).2 _ ⟨Finset.filter_subset_filter _ hM.1,hM.2.mono (Finset.filter_subset ..)⟩
  refine ⟨feasible,?_⟩
  change value w M + strict.card ≤ value w (kept ∪ cells.biUnion best)
  omega

theorem seedRound_gain {B M P : Finset (Edge n)} (w : Edge n → ℕ) (L : ℕ) (z : Fin n → Bool)
    (hm : Feasible B M) (hp : P ⊆ B) (chosen : Finset (Finset (Fin n)))
    (good : ∀ s ∈ chosen, s.card ≤ L ∧ LocalGain M P w s ∧ OrderedGain M P w s) :
    Feasible B (seedRound B M w L z) ∧ value w M +
      (chosen.filter (fun s => ∀ v ∈ regionReads B s, z v = decide (v ∈ s))).card ≤
      value w (seedRound B M w L z) := by
  classical
  apply replaceCells_spec B M w _ _ hm (selectedCells_separated B M z L)
  · intro s hs; exact (Finset.mem_filter.mp hs).2.2.2
  · intro s hs
    obtain ⟨hc,pass⟩ := Finset.mem_filter.mp hs
    obtain ⟨size,g,o⟩ := good s hc
    exact passes_mem_selectedCells B M P w hm.1 hp z L s size g o pass
  · intro s hs
    exact localBest_strict w s hm.1 hp (good s (Finset.mem_filter.mp hs).1).2.1

end MatchingPTAS.Improvement
