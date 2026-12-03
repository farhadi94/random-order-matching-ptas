import MatchingPTAS.WeightAssembly
import Mathlib.Data.Finset.Fold
import Mathlib.Data.List.MinMax
import MatchingPTAS.PrefixInput

/-! Physical decoding with only the rounded weights returned by the
bounded-integer machine. For edges appearing in several offsets, retain
their largest decoded lower bound, then compare the explicitly merged matching for each offset. -/
namespace MatchingPTAS.WeightDecoded
open Finset WeightAssembly
variable {n b : ℕ}

def lower (S : Finset (Record n)) (e : Edge n) : ℚ :=
  (S.filter (fun x => x.edge=e)).fold max 0 Record.weight

theorem lower_le (S : Finset (Record n)) (w : Edge n → ℚ) (correct : ∀ x ∈ S, x.weight ≤ w x.edge)
    (e : Edge n) (he : e ∈ UnknownLength.edgeSet S) : lower S e ≤ w e := by
  classical
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  have nonneg := x.positive.le.trans (correct x hx)
  unfold lower
  exact (Finset.fold_max_le _).mpr ⟨nonneg,fun z hz =>
      (mem_filter.mp hz).2 ▸ correct z (mem_filter.mp hz).1⟩

theorem le_lower (S : Finset (Record n)) (x : Record n) (hx : x ∈ S) : x.weight ≤ lower S x.edge := by
  classical
  unfold lower
  exact (Finset.le_fold_max _).mpr (Or.inr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,le_rfl⟩)

/-- Scan the finite list of explicitly constructed merged matchings and
retain one of maximum returned score. The added empty matching handles
an empty list without an extra hypothesis. -/
def heaviest (w : Edge n → ℚ) (ls : List (Finset (Edge n))) : Finset (Edge n) :=
  ((∅::ls).argmax (weight w)).getD ∅

theorem heaviest_spec (w : Edge n → ℚ) (ls : List (Finset (Edge n))) :
    heaviest w ls ∈ ∅::ls ∧ ∀ M ∈ ls, weight w M ≤ weight w (heaviest w ls) := by
  cases h : (∅::ls).argmax (weight w) with
  | none => simp [List.argmax_eq_none] at h
  | some D =>
    have mem : D ∈ (∅::ls).argmax (weight w) := h
    simp only [heaviest,h,Option.getD_some]
    exact ⟨List.argmax_mem mem,fun M hM => List.le_of_mem_argmax (List.mem_cons_of_mem _ hM) mem⟩

theorem from_offered_candidate (G : GraphInput n) (S : Finset (Record n)) (ls : List (Finset (Edge n)))
    (P : Finset (Edge n)) (hP : P ∈ ls)
    (c : ℝ) (sound : ∀ x ∈ S, x.edge ∈ G.edges ∧ x.weight ≤ G.w x.edge)
    (valid : ∀ M ∈ ls, Feasible (UnknownLength.edgeSet S) M)
    (offer : ∀ e ∈ P, ∃ x ∈ S, x.edge=e ∧ c*(G.w e:ℝ) ≤ (x.weight:ℝ)) :
    let D := heaviest (lower S) ls
    Feasible G.edges D ∧ c*total G.w P ≤ total G.w D := by
  let D := heaviest (lower S) ls
  have best := heaviest_spec (lower S) ls
  have inside : Feasible (UnknownLength.edgeSet S) D := by
    rcases List.mem_cons.mp best.1 with empty | mem
    · change D=∅ at empty; rw [empty]; exact ⟨empty_subset _,by intro v e he; simp at he⟩
    · exact valid D mem
  have sub : UnknownLength.edgeSet S ⊆ G.edges := by
    intro e he; obtain ⟨x,hx,rfl⟩ := mem_image.mp he; exact (sound x hx).1
  refine ⟨⟨inside.1.trans sub,inside.2⟩,?_⟩
  have cmp := (Rat.cast_le (K:=ℝ)).mpr (best.2 P hP)
  have cast (w : Edge n → ℚ) (A : Finset (Edge n)) : (weight w A:ℝ)=total w A :=
    map_sum (Rat.castHom ℝ) w A
  rw [cast,cast] at cmp
  unfold total; rw [mul_sum]
  have each (e) (he : e ∈ P) : c*(G.w e:ℝ) ≤ (lower S e:ℝ) := by
    obtain ⟨x,hx,rfl,h⟩ := offer e he
    exact h.trans (Rat.cast_le.mpr (le_lower S x hx))
  exact (sum_le_sum each).trans (cmp.trans (sum_le_sum (fun e he => Rat.cast_le.mpr
    (lower_le S G.w (fun x hx => (sound x hx).2) e (inside.1 he)))))

end MatchingPTAS.WeightDecoded
