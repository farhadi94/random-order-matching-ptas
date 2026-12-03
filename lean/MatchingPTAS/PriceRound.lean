import MatchingPTAS.PriceRoundDetection

/-! A complete deterministic weighted bipartite progress implication on the
physical input, including the candidate sampling error and both changes of
the eligible subgraph. -/
namespace MatchingPTAS.PriceRound.RoundData
open Finset MatchingPTAS.Price
variable {n : ℕ} (a : RoundData n)

/-- The guarantee of the simultaneous finite collection of sampling calls:
a comparison matching in the tested suffix is compared to a physical
matching with the same test in the newly retained edges. -/
def Capture (τ β : ℝ) (z : Fin n → ℝ) : Prop :=
  ∀ (p : Test a.W τ) (M : Finset (Edge n)), Feasible a.candidates M →
    (∀ e ∈ M, Pass a.W τ p a.side a.wr z e) →
    ∃ N, Feasible a.candidates N ∧ N ⊆ a.Kplus ∧
      (∀ e ∈ N, Pass a.W τ p a.side a.wr z e) ∧
      β*(M.card:ℝ) ≤ N.card+(β*a.mu τ/4)*a.omega

noncomputable def gain (τ m β : ℝ) : ℝ := m*τ^2*β*a.mu τ/8

theorem gain_pos (τ m β : ℝ) (ht : 0 < τ) (hm : 0 < m) (hb : 0 < β) :
    0 < a.gain τ m β := by
  have := a.mu_pos τ ht
  unfold gain
  positivity

theorem step (τ m k β : ℝ) (ht : 0 < τ) (hm : 0 ≤ m) (hk : 0 < k)
    (hmk : m ≤ 2*k) (hb : 0 ≤ β)
    (oldSlack : (1+m*a.W)/k < 8*τ) (reg : m*a.W/2 ≤ 2*τ)
    (z : Fin n → ℝ) (hz : InBox a.W z) (hclose : ∀ v, |z v-a.y m k v| ≤ τ)
    (Q : Finset (Edge n)) (hq : Feasible (select a.G a.F a.side) Q)
    (missed : mass a.w Q ≤ mass a.w (Q ∩ (a.K ∪ a.J)) + τ*a.omega)
    (lost : a.W*(a.Y.card:ℝ) ≤ τ*a.omega)
    (sizeY : (a.Y.card:ℝ) ≤ (β*a.mu τ/4)*a.omega)
    (feeY : 2*a.Y.card*((a.W:ℝ)+m/2*(a.W:ℝ)^2) ≤ (a.gain τ m β/2)*a.omega)
    (capture : a.Capture τ β z)
    (gap : opt a.old a.w + 32*τ*a.omega ≤ mass a.w Q) :
    potential a.old a.wr m k a.W (by positivity) + (a.gain τ m β/2)*a.omega ≤
      potential a.newGraph a.wr m k a.W (by positivity) := by
  classical
  obtain ⟨p,M,hM,hcount,hpass⟩ := a.detect τ m k ht hm hk oldSlack reg z hz hclose Q hq missed lost gap
  obtain ⟨N₀,hn₀,hkeep,hgood,hc⟩ := capture p M hM hpass
  let N := clear a.Y N₀
  have hsub : N ⊆ N₀ := filter_subset _ _
  have hmatch : IsMatching N := hn₀.2.mono hsub
  have hNnew : N ⊆ a.newGraph := by
    intro e he
    obtain ⟨he₀,hl,hr⟩ := mem_filter.mp he
    obtain ⟨_,hcr,heL,heR⟩ := mem_filter.mp (hn₀.1 he₀)
    exact mem_filter.mpr ⟨hkeep he₀,hcr,(a.eligible_agrees _ hl).mpr heL,
      (a.eligible_agrees _ hr).mpr heR⟩
  have hdis : Disjoint a.view N := by
    apply disjoint_left.mpr
    intro e he hn
    exact disjoint_left.mp a.fresh (a.view_sub (mem_filter.mp he).1)
      (mem_filter.mp (hn₀.1 (hsub hn))).1
  have hbad (e) (he : e ∈ N) : 2*τ ≤ deficit a.wr (a.y m k) e :=
    deficit_of_pass _ _ p a.side a.wr _ _ hclose e (hgood e (hsub he))
  have hincr := potential_increases a.view N a.wr m k a.W τ hm hmk (by positivity) ht hmatch hdis hbad
  have hc₀ := clear_card a.Y N₀ hn₀.2
  change (N₀.card:ℝ) ≤ N.card+a.Y.card at hc₀
  have hsize : β*a.mu τ*a.omega/2 ≤ N.card := by
    linarith only [mul_le_mul_of_nonneg_left hcount hb,hc,hc₀,sizeY]
  have hprog : a.gain τ m β*a.omega ≤ N.card*(m*τ^2/4) := by
    unfold gain
    linarith only [mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ m*τ^2/4)]
  have hold := change_vertices a.view a.old a.wr m k a.W hm hk.le (by positivity) a.Y
    (fun _ he => a.old_view he) (by
      intro e he; exact_mod_cast (a.weights e (a.plus_sub (a.old_sub (mem_filter.mp he).1))).2)
  have hnew := change_vertices a.newGraph (a.view ∪ N) a.wr m k a.W hm hk.le (by positivity) a.Y
    (by
      intro e he hl hr
      rcases mem_union.mp he with h|h
      · exact a.old_new (a.view_old h hl hr)
      · exact hNnew h) (by
      intro e he
      rcases mem_union.mp he with h|h
      · exact_mod_cast (a.weights e (a.view_mem h)).2
      · exact_mod_cast (a.weights e (a.plus_sub (hkeep (hsub h)))).2)
  linarith only [hold,hnew,hincr,feeY,hprog]

theorem iterate_box (B : Finset (Edge n)) (w : Edge n → ℝ) (W s m k : ℝ)
    (hW : 0 ≤ W) (t : ℕ) : InBox W (priceIterates B w W s m k t) := by
  intro v
  cases t with
  | zero => exact ⟨le_refl _,hW⟩
  | succ t => exact ⟨le_min hW (le_max_right _ _),min_le_left _ _⟩

theorem iterate_isolate (B : Finset (Edge n)) (w : Edge n → ℝ) (W s m k : ℝ)
    (hW : 0 ≤ W) (hs : 0 ≤ s) (v : Fin n) (hiso : incidentEdges B v = ∅)
    (t : ℕ) : priceIterates B w W s m k t v=0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change min W (max (priceIterates B w W s m k t v -
      s*(1+m*priceIterates B w W s m k t v-k*∑ e ∈ incidentEdges B v, _)) 0)=0
    rw [ih,hiso]
    simp [max_eq_right (neg_nonpos.mpr hs), min_eq_right hW]

end MatchingPTAS.PriceRound.RoundData
