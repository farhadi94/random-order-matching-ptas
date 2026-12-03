import MatchingPTAS.ResourceBank
import MatchingPTAS.PrefixInput

/-! A fixed collection of previously trained selection rules on the
original record stream. At the current cutoff their retained prefix is
physical memory; all later selected records can be recognized and offered
as they arrive. The graph used in the analysis is the union of precisely
these two parts. -/
namespace MatchingPTAS.CausalCall
open Finset UnknownLength Resources
variable {n k cap : ℕ}

def futureHit (f : Fin k → Record n → Bool) (x : Record n) : Bool :=
  (List.finRange k).any (fun i => f i x)

theorem future_hit (f : Fin k → Record n → Bool) (x : Record n) :
    futureHit f x ↔ ∃ i, f i x := by simp [futureHit]

def acceptIn (f : Fin k → Record n → Bool) (U : Finset (Record n)) :=
  U.filter (fun x => futureHit f x)

def referenceRecords (bank : Bank n k cap) (f : Fin k → Record n → Bool) (U : Finset (Record n)) :=
  (retained bank).toFinset ∪ acceptIn f U

def candidateRecords (f : Fin k → Record n → Bool) (test : Record n → Bool) (U : Finset (Record n)) :=
  U.filter (fun x => ¬futureHit f x ∧ test x)

theorem frozen_box (f : Fin k → Record n → Bool) (q : List (Record n)) (bank : Bank n k cap) (j : Fin k) :
    (q.foldl (bankWrite (fun _ => f)) bank) j=(q.filter (f j)).foldl Box.offer (bank j) := by
  induction q generalizing bank with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,ih]
    by_cases h : f j x
    · simp [bankWrite,h]
    · simp [bankWrite,h]

def fits (f : Fin k → Record n → Bool) (bank : Bank n k cap) (q : List (Record n)) : Prop :=
  ∀ j : Fin k, ∃ (rows : List (Record n)) (h : rows.length ≤ cap),
    bank j=Box.live rows h ∧ rows.length+(q.filter (f j)).length ≤ cap

theorem frozen_copy_records (f : Fin k → Record n → Bool) (q : List (Record n)) (bank : Bank n k cap)
    (ok : fits f bank q) (j : Fin k) :
    (((q.foldl (bankWrite (fun _ => f)) bank) j).rows).toFinset =
      (bank j).rows.toFinset ∪ (q.filter (f j)).toFinset := by
  obtain ⟨rows,h,hstate,budget⟩ := ok j
  rw [frozen_box,hstate,Box.fullBuffer cap _ rows budget]
  simp [Box.rows,union_comm]

theorem retained_mem (bank : Bank n k cap) (x : Record n) :
    x ∈ (retained bank).toFinset ↔ ∃ j, x ∈ (bank j).rows := by
  simp [retained]

/-- On every prefix where the caps suffice, nominal selection and the
physically held union agree exactly. Correlated rules and duplicate
offers to different boxes are allowed. -/
theorem frozen_archive (f : Fin k → Record n → Bool) (q : List (Record n)) (bank : Bank n k cap)
    (ok : fits f bank q) :
    (retained (q.foldl (bankWrite (fun _ => f)) bank)).toFinset =
      referenceRecords bank f q.toFinset := by
  ext x
  unfold referenceRecords acceptIn
  rw [retained_mem,mem_union,retained_mem,mem_filter,List.mem_toFinset]
  have slot (j) : x ∈ ((q.foldl (bankWrite (fun _ => f)) bank) j).rows ↔
      x ∈ (bank j).rows ∨ x∈q ∧ f j x := by
    have eq := frozen_copy_records f q bank ok j
    simpa only [List.mem_toFinset,mem_union,List.mem_filter] using
      (Finset.ext_iff.mp eq x)
  simp only [slot,future_hit]
  constructor
  · rintro ⟨j,old | added⟩
    · exact Or.inl ⟨j,old⟩
    · exact Or.inr ⟨added.1,j,added.2⟩
  · rintro (⟨j,h⟩ | ⟨seen,j,h⟩)
    · exact ⟨j,Or.inl h⟩
    · exact ⟨j,Or.inr ⟨seen,h⟩⟩

theorem stable_reference (f : Fin k → Record n → Bool) (q tail : List (Record n)) (bank : Bank n k cap)
    (ok : fits f bank q) :
    referenceRecords (q.foldl (bankWrite (fun _ => f)) bank) f tail.toFinset =
      referenceRecords bank f (q++tail).toFinset := by
  unfold referenceRecords
  rw [frozen_archive f q bank ok]
  ext x
  simp only [referenceRecords,acceptIn,mem_union,mem_filter,List.mem_toFinset,List.mem_append]
  tauto

theorem sets_spec (G : GraphInput n) (f : Fin k → Record n → Bool) (test : Record n → Bool)
    (bank : Bank n k cap) (U : Finset (Record n)) (held : (retained bank).toFinset ⊆ G.records)
    (unseen : U ⊆ G.records) (apart : Disjoint (retained bank).toFinset U) :
    let H := referenceRecords bank f U
    let J := candidateRecords f test U
    H ⊆ G.records ∧ J ⊆ U ∧ Disjoint H J ∧
      Disjoint (edgeSet H) (edgeSet J) ∧ (H \ U)=(retained bank).toFinset := by
  classical
  let H := referenceRecords bank f U
  let J := candidateRecords f test U
  have sub : H ⊆ G.records := union_subset held ((filter_subset _ _).trans unseen)
  have jsub : J ⊆ U := filter_subset _ _
  have dj : Disjoint H J := by
    apply disjoint_left.mpr
    intro x hx hj
    obtain ⟨hu,miss,_⟩ := mem_filter.mp hj
    rcases mem_union.mp hx with old | mark
    · exact disjoint_left.mp apart old hu
    · exact miss (mem_filter.mp mark).2
  refine ⟨sub,jsub,dj,?_,?_⟩
  · apply disjoint_left.mpr
    intro e eh ej
    obtain ⟨x,hx,rfl⟩ := mem_image.mp eh
    obtain ⟨y,hy,eq⟩ := mem_image.mp ej
    have same := record_injective G (unseen (jsub hy)) (sub hx) eq
    exact disjoint_left.mp dj hx (same ▸ hy)
  · ext x; constructor
    · intro hx
      obtain ⟨h,nu⟩ := mem_sdiff.mp hx
      exact (mem_union.mp h).elim id (fun m => (nu (mem_filter.mp m).1).elim)
    · intro hx;exact mem_sdiff.mpr ⟨mem_union_left _ hx,fun u => disjoint_left.mp apart hx u⟩

/-- The supplied physical candidate list uses the frozen stored predicate,
its original record weight and the chosen public test. -/
theorem candidate_list (f : Fin k → Record n → Bool) (test : Record n → Bool) (q : List (Record n)) :
    (q.filter (fun x => !futureHit f x && test x)).toFinset=candidateRecords f test q.toFinset := by
  ext x;simp [candidateRecords]

/-- Outside the earlier original prefix every record is either in the
old reference subgraph or available to the current call. The public
weight/shore test is subsequently applied to the latter set. -/
theorem graph_coverage (G : GraphInput n) (bank : Bank n k cap) (f : Fin k → Record n → Bool)
    (early U : Finset (Record n)) (allRows : G.records ⊆ early ∪ U) :
    G.edges ⊆ edgeSet (referenceRecords bank f U) ∪
      (edgeSet (candidateRecords f (fun _ => true) U) ∪ edgeSet early) := by
  rw [←edgeSet_records G]
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  rcases mem_union.mp (allRows hx) with old | future
  · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ old))
  · by_cases hit : futureHit f x
    · exact mem_union_left _ (mem_image_of_mem _ (mem_union_right _ (mem_filter.mpr ⟨future,hit⟩)))
    · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨future,hit,rfl⟩)))

end MatchingPTAS.CausalCall
