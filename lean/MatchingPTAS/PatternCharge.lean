import MatchingPTAS.BallCharge
import MatchingPTAS.SamplingPatternGeometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Counting rooted physical supports and summing their error by charging each
root to a maximum-degree vertex of its neighborhood. -/
namespace MatchingPTAS.LocalPatterns
variable {n : ℕ}
open Finset

theorem view_card_le_sq (H : Finset (Edge n)) (v : Fin n) (r : ℕ) :
    (view H v r).card ≤ (ball H v r).card^2 := by
  classical
  let B := ball H v r
  simp only [pow_two,← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun e => (e.lo,e.hi))
  · intro e he
    obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp he
    exact Finset.mem_product.mpr ⟨hl,hr⟩
  · intro e _ f _ h
    exact Edge.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem local_support_count (H : Finset (Edge n)) (v : Fin n) (r K k : ℕ)
    (ballBound : (ball H v r).card ≤ (1+2*k)^r) :
    (Concentration.smallSupports (view H v r) K).card ≤
        (K+1)*(1+((1+2*k)^r)^2)^K := by
  apply (Concentration.smallSupports_card _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add_left ((view_card_le_sq H v r).trans (Nat.pow_le_pow_left ballBound _)) 1

/-- This holds for any nonnegative charge, including the minimum of a polynomial
envelope and an accuracy-dependent exponential envelope. -/
theorem charge_nonnegative (s : Fin n → Fin n) (A W : Finset (Fin n)) (cap : Fin n → ℕ)
    (maps : ∀ v ∈ A, s v ∈ W) (fiber : ∀ w, (univ.filter (fun v => s v=w)).card ≤ cap w)
    (cost : Fin n → ℝ) (hc : ∀ w, 0 ≤ cost w) :
    ∑ v ∈ A, cost (s v) ≤ ∑ w ∈ W, (cap w : ℝ)*cost w := by
  rw [← Finset.sum_fiberwise_of_maps_to' maps cost]
  apply Finset.sum_le_sum
  intro w _
  simp only [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hc w)
  exact_mod_cast (Finset.card_le_card
    (show A.filter (fun v => s v=w) ⊆ univ.filter (fun v => s v=w) from
      fun v h => Finset.mem_filter.mpr ⟨mem_univ _,(Finset.mem_filter.mp h).2⟩)).trans (fiber w)

end MatchingPTAS.LocalPatterns
