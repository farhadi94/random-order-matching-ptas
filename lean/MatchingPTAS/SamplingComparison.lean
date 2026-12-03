import MatchingPTAS.SamplingSuffixCapture
import MatchingPTAS.SamplingSuffixLoad

/-! # Partitioning the physical comparison matching after training -/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset
variable {n : ℕ}

private def touched (P : Finset (Edge n)) (B : Finset (Fin n)) := P.filter (fun e => e.lo ∈ B ∨ e.hi ∈ B)

/-- Arbitrarily correlated exceptional vertices destroy at most their count in
a fixed matching. -/
theorem matching_touch_card (P : Finset (Edge n)) (hP : IsMatching P) (B : Finset (Fin n)) :
    (touched P B).card ≤ B.card := by
  classical
  let owner (e : Edge n) := if e.lo ∈ B then e.lo else e.hi
  have inc (e : Edge n) : e.Incident (owner e) := by unfold owner; split <;> simp [Edge.Incident]
  apply Finset.card_le_card_of_injOn owner
  · intro e he; obtain ⟨_, hed⟩ := mem_filter.mp he; unfold owner; split <;> tauto
  · intro e he f hf heq; exact hP (owner e) e (mem_filter.mp he).1 f (mem_filter.mp hf).1 (inc e) (heq ▸ inc f)

/-- Every surviving comparison edge is either kept for certain, or has an
endpoint of high true score. The latter endpoints are automatically distinct. -/
theorem comparison_partition_strong (P S : Finset (Edge n)) (hP : IsMatching P) (B T H : Finset (Fin n))
    (high : ∀ e ∈ P ∩ S, e.lo ∉ B → e.hi ∉ B → (e.lo ∈ T ∧ e.hi ∈ T) ∨ (e.lo ∈ H ∨ e.hi ∈ H)) :
    ∃ M : Finset (Edge n), ∃ Q : Finset (Fin n), M ⊆ P ∩ S ∧ IsMatching M ∧
      (∀ e ∈ M, e.lo ∈ T ∧ e.hi ∈ T) ∧ Q ⊆ H ∧ Q.card ≤ P.card ∧
      P.card ≤ M.card+Q.card+(P \ S).card+B.card := by
  classical
  let A := P ∩ S
  let V := A \ touched A B
  let M := internalEdges V T
  let R := V \ M
  let owner (e : Edge n) := if e.lo ∈ H then e.lo else e.hi
  have sub (e : Edge n) (he : e ∈ V) := (mem_sdiff.mp he).1
  have parent (e : Edge n) (he : e ∈ R) : e ∈ P := (mem_inter.mp (sub _ (mem_sdiff.mp he).1)).1
  have inc (e : Edge n) : e.Incident (owner e) := by dsimp [owner]; split <;> simp [Edge.Incident]
  have inj : Set.InjOn owner (↑R : Set (Edge n)) :=
    fun e he f hf h => hP (owner e) e (parent e he) f (parent f hf) (inc e) (h ▸ inc f)
  have subM : M ⊆ V := Finset.filter_subset _ _
  refine ⟨M,R.image owner, (fun e he => sub e (subM he)), hP.mono (fun e he => (mem_inter.mp (sub e (subM he))).1), (fun e he => (mem_filter.mp he).2), ?_, ?_, ?_⟩
  · intro v hv; obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    obtain ⟨hV,hnM⟩ := mem_sdiff.mp he
    obtain ⟨hA,hnB⟩ := mem_sdiff.mp hV
    have nb : ¬(e.lo ∈ B ∨ e.hi ∈ B) := fun h => hnB (mem_filter.mpr ⟨hA,h⟩)
    have nt : ¬(e.lo ∈ T ∧ e.hi ∈ T) := fun h => hnM (mem_filter.mpr ⟨hV,h⟩)
    have hh := (high e hA (fun l => nb (Or.inl l)) (fun r => nb (Or.inr r))).resolve_left nt
    dsimp [owner]; split <;> tauto
  · rw [Finset.card_image_of_injOn inj]; exact Finset.card_le_card (fun e he => parent e he)
  · rw [Finset.card_image_of_injOn inj]
    have h1 := Finset.card_sdiff_add_card_inter P S
    have h2 := Finset.card_sdiff_add_card_eq_card (show touched A B ⊆ A from Finset.filter_subset _ _)
    have h3 := Finset.card_sdiff_add_card_eq_card subM
    have h4 := matching_touch_card A (hP.mono Finset.inter_subset_left) B
    change R.card+M.card=V.card at h3
    change V.card+(touched A B).card=A.card at h2
    change (P \ S).card+A.card=P.card at h1
    omega

theorem comparison_partition (P S : Finset (Edge n)) (hP : IsMatching P) (B T H : Finset (Fin n))
    (high : ∀ e ∈ P ∩ S, e.lo ∉ B → e.hi ∉ B → (e.lo ∈ T ∧ e.hi ∈ T) ∨ (e.lo ∈ H ∨ e.hi ∈ H)) :
    ∃ M : Finset (Edge n), ∃ Q : Finset (Fin n), M ⊆ P ∩ S ∧ IsMatching M ∧
      (∀ e ∈ M, e.lo ∈ T ∧ e.hi ∈ T) ∧ Q ⊆ H ∧
      P.card ≤ M.card+Q.card+(P \ S).card+B.card := by
  obtain ⟨M,Q,hs,hm,ht,hq,_,hc⟩ := comparison_partition_strong P S hP B T H high
  exact ⟨M,Q,hs,hm,ht,hq,hc⟩

end MatchingPTAS.LoadTransfer
