import MatchingPTAS.UnknownLengthMachine
import MatchingPTAS.WeightAssembly

/-! A bounded-weight archive machine can report the labels on its selected
edges. Projections and provenance are enforced at the original one-pass
machine's state and full input, respectively. -/
namespace MatchingPTAS.WeightBlocks
open Finset UnknownLength
variable {n : ℕ}

structure Labeled (n : ℕ) where
  core : OnePass n
  finish : core.State → PMF (Finset (Record n))
  projects : ∀ s, (finish s).map edgeSet=core.finish s
  retained : ∀ (G : GraphInput n) (q : List (Record n)) (_ : q ∈ G.orders)
      (M : Finset (Record n)), M ∈ ((core.read core.start q).bind finish).support → M ⊆ G.records

noncomputable def labeledKernel (A : Labeled n) (q : List (Record n)) :=
  (A.core.read A.core.start q).bind A.finish
noncomputable def labeledOutput (A : Labeled n) (G : GraphInput n) :=
  G.uniformOrder.bind (labeledKernel A)

theorem output_projects (A : Labeled n) (G : GraphInput n) :
    (labeledOutput A G).map edgeSet=A.core.output G := by
  unfold labeledOutput labeledKernel OnePass.output
  rw [PMF.map_bind]
  congr 1
  funext q
  rw [PMF.map_bind]
  simp only [A.projects]

theorem output_retained (A : Labeled n) (G : GraphInput n) :
    ∀ S ∈ (labeledOutput A G).support, S ⊆ G.records := by
  intro S hs
  obtain ⟨q,hq,hS⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
  exact A.retained G q ((G.mem_orders _).mpr ((G.uniformOrder_support _).mp hq)) S hS

theorem matching_record_count (G : GraphInput n) (S : Finset (Record n)) (sub : S ⊆ G.records)
    (matchS : IsMatching (edgeSet S)) : S.card ≤ n := by
  have inj := (record_injective G).mono (show (S : Set (Record n)) ⊆ ↑G.records from sub)
  have eq : (edgeSet S).card=S.card := card_image_of_injOn inj
  rw [←eq]
  exact WeightAssembly.comparator_size _ matchS

end MatchingPTAS.WeightBlocks
