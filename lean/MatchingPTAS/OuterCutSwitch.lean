import MatchingPTAS.OuterCutPattern

/-! Switching simultaneously on all disjoint exchanges with the prescribed
colors, reserving the monochromatic edges of the seed matching. -/
namespace MatchingPTAS.OuterCut
open Finset Improvement PriceRound
variable {n : ℕ}

def crossing (M : Finset (Edge n)) (side : Fin n → Bool) :=
  M.filter fun e => side e.lo ≠ side e.hi
def reserved (M : Finset (Edge n)) (side : Fin n → Bool) :=
  M.filter fun e => side e.lo = side e.hi

noncomputable def free (M : Finset (Edge n)) (side : Fin n → Bool) : Finset (Fin n) := by
  classical exact univ.filter fun v => ∀ e ∈ M, e.Incident v → side e.lo ≠ side e.hi

private theorem free_iff {M : Finset (Edge n)} {side : Fin n → Bool} {v : Fin n} :
    v ∈ free M side ↔ ∀ e ∈ M, e.Incident v → side e.lo ≠ side e.hi := by
  classical simp [free]

theorem crossing_free {M : Finset (Edge n)} (hm : IsMatching M) {side : Fin n → Bool}
    {e : Edge n} (he : e ∈ crossing M side) {v : Fin n} (hv : e.Incident v) :
    v ∈ free M side := by
  apply free_iff.mpr
  intro f hf hfv
  rw [hm v f hf e (mem_filter.mp he).1 hfv hv]
  exact (mem_filter.mp he).2

theorem value_split (M : Finset (Edge n)) (side : Fin n → Bool) (w : Edge n → ℕ) :
    value w M = value w (reserved M side) + value w (crossing M side) := by
  classical
  simpa only [value,reserved,crossing] using
    (sum_filter_add_sum_filter_not M (fun e : Edge n => side e.lo = side e.hi) w).symm

/-- The reserved matching extends every matching on the free crossing subgraph. -/
theorem combine_reserved {M H H' N : Finset (Edge n)} (side : Fin n → Bool)
    (w : Edge n → ℕ) (hm : Feasible H M) (grow : H ⊆ H')
    (hn : Feasible (select H' (free M side) side) N) :
    Feasible H' (reserved M side ∪ N) ∧
      value w (reserved M side ∪ N) = value w (reserved M side) + value w N := by
  have dis (v) (e) (he : e ∈ reserved M side) (f) (hf : f ∈ N)
      (hev : e.Incident v) (hfv : f.Incident v) : False := by
    obtain ⟨_,_,hl,hr⟩ := mem_filter.mp (hn.1 hf)
    have hv : v ∈ free M side := hfv.elim (fun h => h ▸ hl) (fun h => h ▸ hr)
    exact (free_iff.mp hv e (mem_filter.mp he).1 hev) (mem_filter.mp he).2
  refine ⟨⟨union_subset (fun _ he => grow (hm.1 (mem_filter.mp he).1))
    (fun _ he => (mem_filter.mp (hn.1 he)).1),?_⟩,?_⟩
  · intro v e he f hf hev hfv
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact hm.2 v e (mem_filter.mp he).1 f (mem_filter.mp hf).1 hev hfv
    · exact (dis v e he f hf hev hfv).elim
    · exact (dis v f hf e he hfv hev).elim
    · exact hn.2 v e he f hf hev hfv
  · exact sum_union (disjoint_left.mpr (fun e he hf => dis e.lo e he e hf (.inl rfl) (.inl rfl)))

theorem switch {M P G H : Finset (Edge n)} {w : Edge n → ℕ}
    (hM : Feasible H M) (hH : H ⊆ G) (hP : Feasible G P)
    (sets : Finset (Finset (Fin n))) (add : Finset (Fin n) → Finset (Edge n))
    (side : Fin n → Bool)
    (sep : ∀ s ∈ sets, ∀ t ∈ sets, s ≠ t → Disjoint s t)
    (sub : ∀ s ∈ sets, add s ⊆ P)
    (insideAdd : ∀ s ∈ sets, ∀ e ∈ add s, e.lo ∈ s ∧ e.hi ∈ s)
    (closed : ∀ s ∈ sets, ∀ e ∈ M, e.lo ∈ s ↔ e.hi ∈ s)
    (improves : ∀ s ∈ sets, value w (onSet s M)+1 ≤ value w (add s))
    (oldCross : ∀ s ∈ sets, ∀ e ∈ onSet s M, side e.lo ≠ side e.hi)
    (newCross : ∀ s ∈ sets, ∀ e ∈ add s, side e.lo ≠ side e.hi) :
    ∃ Q, Feasible (select G (free M side) side) Q ∧ Q \ H ⊆ P ∧
      value w (crossing M side)+sets.card ≤ value w Q := by
  classical
  let U := sets.biUnion id
  let A := sets.biUnion add
  let C := crossing M side
  let O := C.filter fun e => e.lo ∉ U
  have addP : A ⊆ P := fun e he => by obtain ⟨s,hs,ha⟩ := mem_biUnion.mp he; exact sub s hs ha
  have stab (e) (he : e ∈ M) : e.lo ∈ U ↔ e.hi ∈ U := by
    constructor <;> intro h <;> obtain ⟨s,hs,hv⟩ := mem_biUnion.mp h
    · exact mem_biUnion.mpr ⟨s,hs,(closed s hs e he).mp hv⟩
    · exact mem_biUnion.mpr ⟨s,hs,(closed s hs e he).mpr hv⟩
  have endpoints {e} (he : e ∈ A) : e.lo ∈ U ∧ e.hi ∈ U := by
    obtain ⟨s,hs,ha⟩ := mem_biUnion.mp he
    have hh := insideAdd s hs e ha
    exact ⟨mem_biUnion.mpr ⟨s,hs,hh.1⟩,mem_biUnion.mpr ⟨s,hs,hh.2⟩⟩
  have dis {e f} (he : e ∈ O) (hf : f ∈ A) {v} (hev : e.Incident v) (hfv : f.Incident v) : False := by
    have hx := endpoints hf
    have hv : v ∈ U := hfv.elim (fun h => h ▸ hx.1) (fun h => h ▸ hx.2)
    have hraw := (mem_filter.mp (mem_filter.mp he).1).1
    exact (mem_filter.mp he).2 (hev.elim (fun h => h ▸ hv) (fun h => (stab e hraw).mpr (h ▸ hv)))
  have freeIn {s} (hs : s ∈ sets) {v} (hv : v ∈ s) : v ∈ free M side := by
    apply free_iff.mpr
    intro e he hev
    have hl : e.lo ∈ s := hev.elim (fun h => h ▸ hv) (fun h => (closed s hs e he).mpr (h ▸ hv))
    exact oldCross s hs e (mem_filter.mpr ⟨he,hl⟩)
  refine ⟨O ∪ A,⟨?_,?_⟩,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with ho|ha
    · have hc := (mem_filter.mp ho).1
      exact mem_filter.mpr ⟨hH (hM.1 (mem_filter.mp hc).1),(mem_filter.mp hc).2,
        crossing_free hM.2 hc (.inl rfl),crossing_free hM.2 hc (.inr rfl)⟩
    · obtain ⟨s,hs,hh⟩ := mem_biUnion.mp ha
      have ends := insideAdd s hs e hh
      exact mem_filter.mpr ⟨hP.1 (addP ha),newCross s hs e hh,freeIn hs ends.1,freeIn hs ends.2⟩
  · intro v e he f hf hev hfv
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact hM.2 v e (mem_filter.mp (mem_filter.mp he).1).1 f (mem_filter.mp (mem_filter.mp hf).1).1 hev hfv
    · exact (dis he hf hev hfv).elim
    · exact (dis hf he hfv hev).elim
    · exact hP.2 v e (addP he) f (addP hf) hev hfv
  · intro e he
    obtain ⟨he',hnH⟩ := mem_sdiff.mp he
    rcases mem_union.mp he' with ho|ha
    · exact (hnH (hM.1 (mem_filter.mp (mem_filter.mp ho).1).1)).elim
    · exact addP ha
  · have disOld : Set.PairwiseDisjoint (↑sets) (fun s => onSet s M) := by
      intro s hs t ht hne
      exact disjoint_left.mpr (fun _ e f => disjoint_left.mp (sep s hs t ht hne)
        (mem_filter.mp e).2 (mem_filter.mp f).2)
    have disAdd : Set.PairwiseDisjoint (↑sets) add := by
      intro s hs t ht hne
      exact disjoint_left.mpr (fun e he hf => disjoint_left.mp (sep s hs t ht hne)
        (insideAdd s hs e he).1 (insideAdd t ht e hf).1)
    have inner_eq : sets.biUnion (fun s => onSet s M) = C.filter (fun e => e.lo ∈ U) := by
      ext e
      constructor
      · intro he
        obtain ⟨s,hs,hin⟩ := mem_biUnion.mp he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hin).1,oldCross s hs e hin⟩,
          mem_biUnion.mpr ⟨s,hs,(mem_filter.mp hin).2⟩⟩
      · intro he
        obtain ⟨hc,hu⟩ := mem_filter.mp he
        obtain ⟨s,hs,hlo⟩ := mem_biUnion.mp hu
        exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨(mem_filter.mp hc).1,hlo⟩⟩
    have massAdd : value w A = ∑ s ∈ sets, value w (add s) := sum_biUnion disAdd
    have massOld : value w (C.filter (fun e => e.lo ∈ U)) = ∑ s ∈ sets, value w (onSet s M) := by
      rw [← inner_eq]; exact sum_biUnion disOld
    have hsplit := sum_filter_add_sum_filter_not C (fun e : Edge n => e.lo ∈ U) w
    change value w (C.filter (fun e => e.lo ∈ U)) + value w O = value w C at hsplit
    change value w C+sets.card ≤ value w (O ∪ A)
    have total : value w (O ∪ A) = value w O+value w A :=
      sum_union (disjoint_left.mpr (fun _ he hf => dis he hf (.inl rfl) (.inl rfl)))
    have hg := sum_le_sum improves
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one] at hg
    omega

end MatchingPTAS.OuterCut
