import MatchingPTAS.CausalCallSchedule
import MatchingPTAS.PriceRoundBounds

/-! During estimation a synthetic subgraph is formed from the replayed and
newly arrived sparse reference records. Their actual tag masks in memory
recover the part belonging to any earlier outer graph, even though the
rest of that graph has not yet arrived. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength PriceRound
variable {n k cap : ℕ}

def markedEarlier (b : Vector (Box (Record n) cap) k) (c : ℕ) (Q : Finset (Record n)) :=
  Q.filter (fun x=>beforeHit c (knownTags b x))

theorem read_sparse_mask (b : Vector (Box (Record n) cap) k) (votes : Record n→Vector Bool k) (c : ℕ)
    (U Q : Finset (Record n)) (seen : ∀x∈Q,x∈sourceRows b) (new : ∀x∈U,x∉sourceRows b) :
    markedEarlier b c Q=Q∩tagged b votes c U := by
  ext x
  by_cases hx : x∈Q
  · have stored:=seen x hx
    have hu : x∉U := fun h=>new _ h stored
    simp [markedEarlier,tagged,maskRows,hx,stored,hu]
  · simp [markedEarlier,hx]

theorem read_sparse_graph (G : GraphInput n) (b : Vector (Box (Record n) cap) k)
    (votes : Record n→Vector Bool k) (c : ℕ) (U Q : Finset (Record n))
    (old : ∀x∈sourceRows b,x∈G.records) (rows : U ⊆ G.records)
    (seen : ∀x∈Q,x∈sourceRows b) (new : ∀x∈U,x∉sourceRows b) (X : Finset (Fin n)) :
    clear X (edgeSet (markedEarlier b c Q))=clear X (edgeSet (tagged b votes c U) ∩ edgeSet Q) := by
  rw [read_sparse_mask b votes c U Q seen new]
  congr 1
  ext e
  constructor
  · intro h;obtain ⟨x,hx,rfl⟩:=mem_image.mp h
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hx).2,mem_image_of_mem _ (mem_inter.mp hx).1⟩
  · intro h
    obtain ⟨x,hx,xe⟩:=mem_image.mp (mem_inter.mp h).1
    obtain ⟨y,hy,ye⟩:=mem_image.mp (mem_inter.mp h).2
    have xG : x∈G.records := by
      rcases mem_union.mp hx with h|h
      · exact old _ (List.mem_filter.mp (List.mem_toFinset.mp h)).1
      · exact rows (mem_filter.mp h).1
    have eq:=record_injective G xG (old y (seen y hy)) (xe.trans ye.symm)
    exact mem_image.mpr ⟨x,mem_inter.mpr ⟨eq ▸ hy,hx⟩,xe⟩

/-- Apply the scorer at the end of its reference interval. Every synthetic
support Q may use any of the offered, known-K rows. The expression computed
from the new physical bank agrees with the full earlier H intersected
with Q as defined before the interval began. -/
theorem train_then_read (G : GraphInput n) (b : Vector (Box (Record n) cap) k)
    (votes : Record n→Vector Bool k) (c d : ℕ) (q tail : List (Record n)) (Q : Finset (Record n))
    (X : Finset (Fin n)) (space : fits (votesOf votes) (bankOf b) q)
    (fresh : ∀x∈q,x∉sourceRows b) (later : ∀x∈tail,x∉sourceRows b ∧ x∉q)
    (old : ∀x∈sourceRows b,x∈G.records) (input : ∀x∈q++tail,x∈G.records)
    (sample : Q ⊆ (maskRows b (fun mask _ => beforeHit d mask)).toFinset ∪
      q.toFinset.filter (fun x=>beforeHit d (votes x))) :
    clear X (edgeSet (markedEarlier (advance b votes q) c Q))=
      clear X (edgeSet (tagged b votes c (q++tail).toFinset) ∩ edgeSet Q) := by
  let b' := advance b votes q
  have old' (x) (hx : x∈sourceRows b') : x∈sourceRows b ∨ x∈q := by
    obtain ⟨j,hj⟩ := (sourceRows_iff _ _).mp hx
    rcases (advanced_mem b votes q space j x).mp hj with a|a
    · exact Or.inl ((sourceRows_iff _ _).mpr ⟨j,a⟩)
    · exact Or.inr a.1
  have grp := exact_mask_prefix b votes q space fresh (fun mask _=>beforeHit d mask)
    (fun x h=>by obtain ⟨i,_,yes⟩ := (before_iff _ _).mp h; exact ⟨i,yes⟩)
  rw [←grp] at sample
  rw [←tagged_history b votes c q tail space fresh]
  apply read_sparse_graph G b' votes c tail.toFinset Q _ _ _ _ X
  · intro x hx;exact (old' x hx).elim (old x) (fun h=>input _ (List.mem_append_left _ h))
  · intro x hx;exact input _ (List.mem_append_right _ (List.mem_toFinset.mp hx))
  · intro x hx;exact (List.mem_filter.mp (List.mem_toFinset.mp (sample hx))).1
  · intro x hx h;have far:=later x (List.mem_toFinset.mp hx);exact (old' x h).elim far.1 far.2

end MatchingPTAS.CausalCall
