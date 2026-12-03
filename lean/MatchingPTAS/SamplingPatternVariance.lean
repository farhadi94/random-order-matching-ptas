import MatchingPTAS.SamplingPatternGeometry
import MatchingPTAS.SamplingPatternTail

/-! # The squared-influence budget for one physical neighbor estimator

Each term uses one candidate edge and a bounded-size physical reference support in
the rooted view at its opposite endpoint. The coordinate universe may contain any
number of unrelated labels; their influences vanish.
-/
noncomputable section
namespace MatchingPTAS.Concentration
open Finset LocalPatterns
variable {n m : ℕ}

abbrev NeighborTerm (H J : Finset (Edge n)) (v : Fin n) (R K : ℕ) := ↥(tagged H (incident J v) v R K)

def tagSupport {H J : Finset (Edge n)} {v : Fin n} {R K : ℕ} (code : Edge n ↪ Fin m)
    (i : NeighborTerm H J v R K) : Finset (Fin m) := i.val.2.map code

def tagCandidate {H J : Finset (Edge n)} {v : Fin n} {R K : ℕ} (code : Edge n ↪ Fin m)
    (i : NeighborTerm H J v R K) : Fin m := code i.val.1

/-- The sum of squared coordinate influences of the actual tag family is bounded
by the number of relevant clocks times the square of the maximum charge per clock. -/
theorem physical_influence_budget (H J : Finset (Edge n)) (v : Fin n) (R K B Vb D : ℕ)
    (hB : ∀ w, (ball H w R).card ≤ B) (hV : ∀ w, (view H w R).card ≤ Vb) (hD : (incident J v).card ≤ D)
    (code : Edge n ↪ Fin m) (w : NeighborTerm H J v R K → ℚ) (W : ℝ) (hW : 0 ≤ W) (hw : ∀ a, |(w a : ℝ)| ≤ W) :
    (∑ x, (influence w (tagSupport code) (tagCandidate code) x)^2) ≤
      (D*(1+Vb) : ℕ) * ((((1+B)*((K+1)*(1+Vb)^K) : ℕ) : ℝ)*W)^2 := by
  classical
  let Q := NeighborTerm H J v R K
  let I (x : Fin m) := influence w (tagSupport code) (tagCandidate code) x
  let L := (1+B)*((K+1)*(1+Vb)^K)
  let T := (touched H J v R).map code
  have same (e : Edge n) (a : Q) :
      (code e ∈ tagSupport code a ∨ code e = tagCandidate code a) ↔ (e = a.val.1 ∨ e ∈ a.val.2) := by
    simp [tagSupport, tagCandidate, or_comm]
  have bound (e : Edge n) : I (code e) ≤ L*W := by
    let C := univ.filter (fun a : Q => e = a.val.1 ∨ e ∈ a.val.2)
    have hc : C.card ≤ L := by
      apply le_trans _ (chargedTerms_card H J v R K B Vb hB hV e)
      exact Finset.card_le_card_of_injOn Subtype.val
        (fun a ha => mem_filter.mpr ⟨a.property, (mem_filter.mp ha).2⟩) (fun _ _ _ _ h => Subtype.ext h)
    calc
      I (code e) ≤ ∑ a : Q, if e = a.val.1 ∨ e ∈ a.val.2 then W else 0 := by
        apply Finset.sum_le_sum; intro a _; rw [if_congr (same e a) rfl rfl]; split_ifs <;> simp [hw]
      _ = (C.card : ℝ)*W := by rw [← Finset.sum_filter]; simp [C]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hW
  have van (x : Fin m) (hx : x ∉ T) : I x = 0 := by
    apply Finset.sum_eq_zero; intro a _
    have hn : ¬(x ∈ tagSupport code a ∨ x = tagCandidate code a) := by
      intro hh; apply hx
      obtain ⟨e, he, hmem⟩ : ∃ e : Edge n, code e = x ∧ (e = a.val.1 ∨ e ∈ a.val.2) := by
        rcases hh with h | h
        · obtain ⟨e, he, hx'⟩ := Finset.mem_map.mp h; exact ⟨e, hx', Or.inr he⟩
        · exact ⟨a.val.1, h.symm, Or.inl rfl⟩
      exact Finset.mem_map.mpr ⟨e, charged_touched ⟨a.val, mem_filter.mpr ⟨a.property, hmem⟩⟩, he⟩
    exact if_neg hn
  have hrow (x : Fin m) : I x ^ 2 ≤ (if x ∈ T then (L*W)^2 else 0) := by
    by_cases hx : x ∈ T
    · obtain ⟨e, _, he⟩ := Finset.mem_map.mp hx; rw [if_pos hx, ← he]
      have non : 0 ≤ I (code e) := Finset.sum_nonneg (fun _ _ => by split <;> positivity)
      exact pow_le_pow_left₀ non (bound e) _
    · simp [hx, van x hx]
  change (∑ x, I x^2) ≤ _
  calc
    _ ≤ _ := Finset.sum_le_sum (fun x _ => hrow x)
    _ = (T.card:ℝ)*(L*W)^2 := by rw [← Finset.sum_filter]; simp
    _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); simp only [T, Finset.card_map]; exact_mod_cast touched_card H J v R D Vb hD hV

end MatchingPTAS.Concentration
