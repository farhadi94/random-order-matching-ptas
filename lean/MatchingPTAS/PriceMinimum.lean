import MatchingPTAS.PriceConvexity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-! The potential is defined by an attained minimum on the box of prices. -/
namespace MatchingPTAS.Price

noncomputable section
variable {n : ℕ}

theorem exists_price_minimum (B : Finset (Edge n)) (w : Edge n → ℝ) (m k W : ℝ)
    (hW : 0 ≤ W) :
    ∃ y, InBox W y ∧ ∀ p, InBox W p → objective B w m k y ≤ objective B w m k p := by
  let box := Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => W)
  have hcompact : IsCompact box := isCompact_Icc
  have hne : box.Nonempty := ⟨fun _ => 0, le_refl _, fun _ => hW⟩
  have hc : Continuous (objective B w m k) := by
    unfold objective deficit
    fun_prop
  obtain ⟨y, hy, hmin⟩ := hcompact.exists_isMinOn hne hc.continuousOn
  exact ⟨y, fun v => ⟨hy.1 v, hy.2 v⟩, fun p hp =>
    hmin (show p ∈ box from ⟨fun v => (hp v).1, fun v => (hp v).2⟩)⟩

def bestPrices (B : Finset (Edge n)) (w : Edge n → ℝ) (m k W : ℝ) (hW : 0 ≤ W) :
    Fin n → ℝ := (exists_price_minimum B w m k W hW).choose

def potential (B : Finset (Edge n)) (w : Edge n → ℝ) (m k W : ℝ) (hW : 0 ≤ W) : ℝ :=
  objective B w m k (bestPrices B w m k W hW)

/-- The progress inequality for the actual minimum before and after adding the
violations, without a growth or minimizer existence hypothesis. -/
theorem potential_increases (B N : Finset (Edge n)) (w : Edge n → ℝ) (m k W τ : ℝ)
    (hm : 0 ≤ m) (hk : m ≤ 2*k) (hW : 0 ≤ W) (hτ : 0 < τ)
    (hN : IsMatching N) (fresh : Disjoint B N)
    (bad : ∀ e ∈ N, 2*τ ≤ deficit w (bestPrices B w m k W hW) e) :
    potential B w m k W hW + N.card*(m*τ^2/4) ≤ potential (B ∪ N) w m k W hW := by
  have old := (exists_price_minimum B w m k W hW).choose_spec
  have newMin := (exists_price_minimum (B ∪ N) w m k W hW).choose_spec
  exact progress_at_minimizer B N w _ _ m k W τ hm hk hτ old.1 newMin.1 hN fresh old.2 bad

end
end MatchingPTAS.Price
