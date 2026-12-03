import MatchingPTAS.SamplingDriver
import MatchingPTAS.SamplingComparison

/-! # Which trained vertices can invalidate a comparison edge -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LoadTransfer
variable {n : ℕ}

def degreeDepartures (cfg : Config n) (b : ℕ → Batch n) (N : ℕ) (C : Finset (Fin n)) :=
  C.filter (fun v => exit cfg b N v < N ∧ (run cfg b N).byLoad[v.val]=false)

def regularHits (cfg : Config n) (b : ℕ → Batch n) (N : ℕ) (C E : Finset (Fin n)) :=
  (C \ E).filter (fun v => exit cfg b N v < N ∧ (run cfg b N).byLoad[v.val]=true)

def excluded (cfg : Config n) (b : ℕ → Batch n) (N : ℕ) (F C E : Finset (Fin n)) :=
  (F \ C) ∪ E ∪ degreeDepartures cfg b N C

/-- This is the exact classification used with the comparison matching: an
edge whose endpoints avoid the three exceptional sets either joins two final
active vertices or contains a regular load-test departure. -/
theorem stopping_dichotomy (cfg : Config n) (b : ℕ → Batch n) (N : ℕ) (F C E : Finset (Fin n))
    (e : Edge n) (hF : e.lo ∈ F ∧ e.hi ∈ F)
    (hl : e.lo ∉ excluded cfg b N F C E) (hr : e.hi ∉ excluded cfg b N F C E) :
    (e.lo ∈ activeVertices (exit cfg b N) N ∧ e.hi ∈ activeVertices (exit cfg b N) N) ∨
    (e.lo ∈ regularHits cfg b N C E ∨ e.hi ∈ regularHits cfg b N C E) := by
  classical
  have one (v : Fin n) (hv : v ∈ F) (ok : v ∉ excluded cfg b N F C E) :
      v ∈ activeVertices (exit cfg b N) N ∨ v ∈ regularHits cfg b N C E := by
    by_cases live : N ≤ exit cfg b N v
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,live⟩)
    · have hc : v ∈ C := by by_contra hn; exact ok (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hv,hn⟩)))
      have ne : v ∉ E := fun h => ok (mem_union_left _ (mem_union_right _ h))
      have ht : (run cfg b N).byLoad[v.val]=true := by
        cases hz : (run cfg b N).byLoad[v.val]
        · exact False.elim (ok (mem_union_right _ (mem_filter.mpr ⟨hc,lt_of_not_ge live,hz⟩)))
        · rfl
      exact Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc,ne⟩,lt_of_not_ge live,ht⟩)
  rcases one _ hF.1 hl with l | l <;> rcases one _ hF.2 hr with r | r <;> tauto

theorem excluded_size (cfg : Config n) (b : ℕ → Batch n) (N : ℕ) (F C E : Finset (Fin n)) :
    (excluded cfg b N F C E).card ≤ (F \ C).card+E.card+(degreeDepartures cfg b N C).card := by
  calc
    _ ≤ ((F \ C) ∪ E).card + (degreeDepartures cfg b N C).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _

end MatchingPTAS.SamplingDriver
