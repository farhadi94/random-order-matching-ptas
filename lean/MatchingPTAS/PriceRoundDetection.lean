import MatchingPTAS.PriceRoundBounds

/-! Detecting a common test with many genuine, still available comparison
edges, under a deficit in the optimum of the stored subgraph. -/
namespace MatchingPTAS.PriceRound
open Finset MatchingPTAS.Price
variable {n : ℕ}

def select (G : Finset (Edge n)) (F : Finset (Fin n)) (side : Fin n → Bool) := G.filter
  (fun e => side e.lo ≠ side e.hi ∧ e.lo ∈ F ∧ e.hi ∈ F)

structure RoundData (n : ℕ) where
  G : Finset (Edge n)
  K : Finset (Edge n)
  K₀ : Finset (Edge n)
  J : Finset (Edge n)
  Kplus : Finset (Edge n)
  F : Finset (Fin n)
  F' : Finset (Fin n)
  Y : Finset (Fin n)
  side : Fin n → Bool
  w : Edge n → ℕ
  W : ℕ
  positive : 0 < W
  weights : ∀ e ∈ G, 1 ≤ w e ∧ w e ≤ W
  view_sub : K₀ ⊆ K
  old_sub : K ⊆ Kplus
  plus_sub : Kplus ⊆ G
  suffix_sub : J ⊆ G
  fresh : Disjoint K J
  view_agrees : ∀ e ∈ K, e.lo ∉ Y → e.hi ∉ Y → e ∈ K₀
  eligible_agrees : ∀ v ∉ Y, v ∈ F ↔ v ∈ F'

namespace RoundData
variable (a : RoundData n)
abbrev old := select a.K a.F a.side
abbrev view := select a.K₀ a.F' a.side
abbrev newGraph := select a.Kplus a.F a.side
abbrev candidates := select a.J a.F' a.side
abbrev wr (e : Edge n) : ℝ := (a.w e:ℝ)
noncomputable def omega := opt a.G a.w
noncomputable def y (m k : ℝ) := bestPrices a.view a.wr m k a.W (by positivity)
noncomputable def mu (τ : ℝ) : ℝ := 16*τ/(a.W*(testCount a.W τ:ℝ))

theorem omega_nonneg : 0 ≤ a.omega := by unfold omega opt mass; positivity

theorem view_mem {e : Edge n} (he : e ∈ a.view) : e ∈ a.G :=
  a.plus_sub (a.old_sub (a.view_sub (mem_filter.mp he).1))
theorem view_old {e : Edge n} (he : e ∈ a.view) (hl : e.lo ∉ a.Y) (hr : e.hi ∉ a.Y) : e ∈ a.old := by
  obtain ⟨hb,hc,hf,hf'⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨a.view_sub hb,hc,(a.eligible_agrees _ hl).mpr hf,(a.eligible_agrees _ hr).mpr hf'⟩
theorem old_view {e : Edge n} (he : e ∈ a.old) (hl : e.lo ∉ a.Y) (hr : e.hi ∉ a.Y) : e ∈ a.view := by
  obtain ⟨hb,hc,hf,hf'⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨a.view_agrees _ hb hl hr,hc,
    (a.eligible_agrees _ hl).mp hf,(a.eligible_agrees _ hr).mp hf'⟩
theorem old_new : a.old ⊆ a.newGraph := by
  intro e he
  exact mem_filter.mpr ⟨a.old_sub (mem_filter.mp he).1,(mem_filter.mp he).2⟩
theorem view_opt : opt a.view a.w ≤ a.omega := by
  apply mass_le_opt
  have h := (optimumMatching_spec a.view (fun e => (a.w e:ℚ))).1
  exact ⟨fun _ he => a.view_mem (h.1 he),h.2⟩

theorem mu_pos (τ : ℝ) (ht : 0 < τ) : 0 < a.mu τ := by
  have hW : 0 < (a.W:ℝ) := by exact_mod_cast a.positive
  have hT : 0 < (testCount a.W τ:ℝ) := by exact_mod_cast testCount_pos a.W τ
  unfold mu
  positivity

/-- Only loss from labels no longer available and from vertices whose local
membership changed is assumed. The returned edges are in the physical suffix. -/
theorem detect (τ m k : ℝ) (ht : 0 < τ) (hm : 0 ≤ m) (hk : 0 < k)
    (oldSlack : (1+m*a.W)/k < 8*τ) (reg : m*a.W/2 ≤ 2*τ)
    (z : Fin n → ℝ) (hz : InBox a.W z) (hclose : ∀ v, |z v-a.y m k v| ≤ τ)
    (Q : Finset (Edge n)) (hq : Feasible (select a.G a.F a.side) Q)
    (missed : mass a.w Q ≤ mass a.w (Q ∩ (a.K ∪ a.J)) + τ*a.omega)
    (lost : a.W*(a.Y.card:ℝ) ≤ τ*a.omega)
    (gap : opt a.old a.w + 32*τ*a.omega ≤ mass a.w Q) :
    ∃ p : Test a.W τ, ∃ M, Feasible a.candidates M ∧ a.mu τ*a.omega ≤ M.card ∧
      ∀ e ∈ M, Pass a.W τ p a.side a.wr z e := by
  classical
  let A := Q ∩ (a.K ∪ a.J)
  let Q₀ := clear a.Y A
  have hAQ : A ⊆ Q := inter_subset_left
  have hQ₀A : Q₀ ⊆ A := filter_subset _ _
  have hQ₀Q := hQ₀A.trans hAQ
  have hG (e) (he : e ∈ Q) : e ∈ a.G := (mem_filter.mp (hq.1 he)).1
  have hweight := clear_mass a.Y A (hq.2.mono hAQ) a.w a.W
    (fun e he => (a.weights e (hG e (hAQ he))).2)
  change mass a.w A ≤ mass a.w Q₀ + _ at hweight
  change mass a.w Q ≤ mass a.w A + _ at missed
  have hQcard : (Q₀.card:ℝ) ≤ a.omega := calc
    _ = ∑ _e ∈ Q₀, (1:ℝ) := by simp
    _ ≤ mass a.w Q₀ := sum_le_sum (by
      intro e he; exact_mod_cast (a.weights e (hG e (hQ₀Q he))).1)
    _ ≤ _ := mass_le_opt _ _ _ ⟨fun e he => hG e (hQ₀Q he),hq.2.mono hQ₀Q⟩
  have optLoss := opt_change a.view a.old a.Y a.w a.W
    (fun e he => (a.weights e (a.view_mem he)).2) (fun _ he => a.view_old he)
  have hp := BipartiteDual.potential_le_optimum a.view a.side a.w a.W
    (fun _ he => (mem_filter.mp he).2.1) (fun e he => (a.weights e (a.view_mem he)).2) m k hm
  rw [weight_cast] at hp
  change potential a.view a.wr m k a.W _ ≤ (1+m*(a.W:ℝ)/2)*opt a.view a.w at hp
  have hreg := mul_le_mul_of_nonneg_right reg a.omega_nonneg
  have hvb := mul_le_mul_of_nonneg_left a.view_opt (by positivity : 0 ≤ m*(a.W:ℝ)/2)
  have hprices := prices_le_potential a.view a.wr m k a.W hm hk.le (by positivity)
  have hgap : (∑ v, a.y m k v) + 24*τ*a.omega ≤ mass a.w Q₀ := by
    unfold y; linarith only [hprices,hp,hreg,hvb,optLoss,lost,gap,missed,hweight,mul_nonneg ht.le a.omega_nonneg]
  have hbox := (exists_price_minimum a.view a.wr m k a.W (by positivity)).choose_spec.1
  obtain ⟨D,hDQ,hDm,hsize,hdef⟩ := many_large_deficits Q₀ (hq.2.mono hQ₀Q)
    a.w a.W (fun e he => (a.weights e (hG e (hQ₀Q he))).2)
    (a.y m k) (fun v => (hbox v).1) τ a.omega ht.le hQcard hgap
  obtain ⟨p,M,hMD,hM,hcount,hpass⟩ := exists_grid_matching a.W τ ht a.side a.wr (a.y m k) z hz
    hclose D hDm hdef
  refine ⟨p,M,⟨?_,hM⟩,?_,hpass⟩
  · intro e he
    have hq₀ := hDQ (hMD he)
    obtain ⟨ha,hl,hr⟩ := mem_filter.mp hq₀
    obtain ⟨hq',hu⟩ := mem_inter.mp ha
    obtain ⟨hg,hc,hf,hf'⟩ := mem_filter.mp (hq.1 hq')
    have hnot : e ∉ a.K := by
      intro hold
      have hb := a.old_view (mem_filter.mpr ⟨hold,hc,hf,hf'⟩) hl hr
      have hw : a.wr e ≤ a.W := by exact_mod_cast (a.weights e hg).2
      have hu' := old_edge_deficit_le a.view a.wr m k a.W hm hk (by positivity) e hb hw
      exact (not_lt_of_ge (hdef e (hMD he))) (hu'.trans_lt oldSlack)
    exact mem_filter.mpr ⟨(mem_union.mp hu).resolve_left hnot,hc,
      (a.eligible_agrees _ hl).mp hf,(a.eligible_agrees _ hr).mp hf'⟩
  · have hT : 0 < (testCount a.W τ:ℝ) := by exact_mod_cast testCount_pos a.W τ
    have hW : 0 < (a.W:ℝ) := by exact_mod_cast a.positive
    have hc : (D.card:ℝ) ≤ (testCount a.W τ:ℝ)*M.card := by exact_mod_cast hcount
    have prod := mul_le_mul_of_nonneg_left hc hW.le
    unfold mu
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos hW hT)]
    linarith only [hsize,prod]

end RoundData
end MatchingPTAS.PriceRound
