import MatchingPTAS.SmallMatching
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Assigning the physical hash groups to a fixed rank-sized cover -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset
variable {n k : ℕ}

theorem cover_coordinates (S : Finset (Edge n)) (Z : Finset (Fin n)) (hk : 0<k) (hn : 0<n) (sz : Z.card ≤ k)
    (covers : ∀ e ∈ S, e.lo ∈ Z ∨ e.hi ∈ Z) :
    ∃ owner : Edge n → Fin k, ∃ cover : Fin k → Fin n, ∀ e ∈ S, e.Incident (cover (owner e)) := by
  classical
  let enc (v : Z) : Fin k := ⟨(Z.equivFin v).val,(Z.equivFin v).isLt.trans_le sz⟩
  let dec (i : Fin k) : Fin n := if h : i.val<Z.card then (Z.equivFin.symm ⟨i.val,h⟩).val else ⟨0,hn⟩
  have back (v : Z) : dec (enc v)=v.val := by simp [dec,enc,(Z.equivFin v).isLt]
  let own (e : Edge n) : Fin k := if a : e.lo ∈ Z then enc ⟨e.lo,a⟩ else if b : e.hi ∈ Z then enc ⟨e.hi,b⟩ else ⟨0,hk⟩
  refine ⟨own,dec,?_⟩; intro e he
  by_cases hl : e.lo ∈ Z
  · exact Or.inl (by simpa only [own,dif_pos hl] using back ⟨e.lo,hl⟩)
  · have hr := (covers e he).resolve_left hl
    exact Or.inr (by simpa only [own,dif_neg hl,dif_pos hr] using back ⟨e.hi,hr⟩)

theorem maximum_coordinate_cover (G : Finset (Edge n)) (S : Finset (Edge n)) (sub : S ⊆ G)
    (r : ℕ) (hr : 0<r) (hn : 0<n) (M : Finset (Edge n)) (feasible : Feasible G M)
    (best : ∀ N, Feasible G N → N.card ≤ M.card) (rank : M.card ≤ r) :
    ∃ owner : Edge n → Fin (2*r), ∃ cover : Fin (2*r) → Fin n, ∀ e ∈ S, e.Incident (cover (owner e)) := by
  apply cover_coordinates S (coveredVertices M) (by omega) hn
    ((card_coveredVertices_le M).trans (Nat.mul_le_mul_left _ rank))
  intro e he; exact maximum_covers feasible best (sub he)

end MatchingPTAS.Acquisition
