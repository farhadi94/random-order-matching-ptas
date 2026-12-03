import MatchingPTAS.Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The full-input buffer suffices when the matching number is small. -/
namespace MatchingPTAS

variable {n : ℕ}

private def endpoints (e : Edge n) : Finset (Fin n) := {e.lo, e.hi}

def coveredVertices (M : Finset (Edge n)) : Finset (Fin n) := M.biUnion endpoints

theorem mem_coveredVertices {v : Fin n} {M : Finset (Edge n)} :
    v ∈ coveredVertices M ↔ ∃ e ∈ M, e.Incident v := by
  simp [coveredVertices, endpoints, Edge.Incident]

theorem card_coveredVertices_le (M : Finset (Edge n)) :
    (coveredVertices M).card ≤ 2 * M.card := by
  calc
    (coveredVertices M).card ≤ M.card * 2 :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => Finset.card_le_two)
    _ = _ := Nat.mul_comm _ _

private def otherEnd (v : Fin n) (e : Edge n) : Fin n := if v = e.lo then e.hi else e.lo

private theorem otherEnd_injective {v : Fin n} {e f : Edge n} (he : e.Incident v)
    (hf : f.Incident v) (hv : otherEnd v e = otherEnd v f) : e = f := by
  rcases he with he | he <;> rcases hf with hf | hf
  · exact Edge.ext (he.symm.trans hf) (by simpa only [otherEnd, if_pos he, if_pos hf] using hv)
  · have hne : v ≠ f.lo := hf ▸ (ne_of_gt f.lt)
    have h := hv
    simp only [otherEnd, if_pos he, if_neg hne] at h
    have := e.lt
    have := f.lt
    omega
  · have hne : v ≠ e.lo := he ▸ (ne_of_gt e.lt)
    have h := hv
    simp only [otherEnd, if_neg hne, if_pos hf] at h
    have := e.lt
    have := f.lt
    omega
  · have hne : v ≠ e.lo := he ▸ (ne_of_gt e.lt)
    have hnf : v ≠ f.lo := hf ▸ (ne_of_gt f.lt)
    exact Edge.ext (by simpa [otherEnd, if_neg hne, if_neg hnf] using hv) (he.symm.trans hf)

theorem incident_edge_count (E : Finset (Edge n)) (v : Fin n) :
    (E.filter (fun e => v = e.lo ∨ v = e.hi)).card ≤ n := by
  calc
    _ ≤ (Finset.univ : Finset (Fin n)).card := by
      apply Finset.card_le_card_of_injOn (otherEnd v) (fun _ _ => Finset.mem_univ _)
      intro a ha b hb hab
      exact otherEnd_injective (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
    _ = n := by simp

private theorem insert_disjoint {M : Finset (Edge n)} {e : Edge n} (hm : IsMatching M)
    (hdis : ∀ v, e.Incident v → v ∉ coveredVertices M) : IsMatching (insert e M) := by
  intro v a ha b hb hav hbv
  rcases Finset.mem_insert.mp ha with hax | haM <;> rcases Finset.mem_insert.mp hb with hbx | hbM
  · exact hax.trans hbx.symm
  · exact False.elim (hdis _ (hax ▸ hav) (mem_coveredVertices.mpr ⟨b, hbM, hbv⟩))
  · exact False.elim (hdis _ (hbx ▸ hbv) (mem_coveredVertices.mpr ⟨a, haM, hav⟩))
  · exact hm v a haM b hbM hav hbv

theorem maximum_covers {E M : Finset (Edge n)} (hM : Feasible E M)
    (hmax : ∀ N, Feasible E N → N.card ≤ M.card) {e : Edge n} (he : e ∈ E) :
    e.lo ∈ coveredVertices M ∨ e.hi ∈ coveredVertices M := by
  by_contra! h
  have hd : ∀ v, e.Incident v → v ∉ coveredVertices M := by
    rintro v (rfl | rfl)
    · exact h.1
    · exact h.2
  have hnot : e ∉ M := fun hm => h.1 (mem_coveredVertices.mpr ⟨e, hm, Or.inl rfl⟩)
  have hle := hmax (insert e M) ⟨Finset.insert_subset he hM.1, insert_disjoint hM.2 hd⟩
  simp [Finset.card_insert_of_notMem hnot] at hle

/-- Every edge meets an endpoint of a maximum matching. Each endpoint has at most
`n` incident edges, so an edge buffer with `2 * n * M.card` slots cannot overflow. -/
theorem small_matching_buffer {E M : Finset (Edge n)} (hM : Feasible E M)
    (hmax : ∀ N, Feasible E N → N.card ≤ M.card) : E.card ≤ 2 * n * M.card := by
  let incident := fun v : Fin n => E.filter (fun e => v = e.lo ∨ v = e.hi)
  have cover : E ⊆ (coveredVertices M).biUnion incident := by
    intro e he
    rcases maximum_covers hM hmax he with hl | hr
    · exact Finset.mem_biUnion.mpr ⟨e.lo, hl, Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨e.hi, hr, Finset.mem_filter.mpr ⟨he, Or.inr rfl⟩⟩
  calc
    E.card ≤ ((coveredVertices M).biUnion incident).card := Finset.card_le_card cover
    _ ≤ (coveredVertices M).card * n :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun v _ => incident_edge_count E v)
    _ ≤ (2 * M.card) * n := Nat.mul_le_mul_right _ (card_coveredVertices_le M)
    _ = _ := by ac_rfl

end MatchingPTAS
