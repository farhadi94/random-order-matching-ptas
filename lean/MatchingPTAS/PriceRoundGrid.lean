import MatchingPTAS.PriceOptimalityIteration
import MatchingPTAS.BipartiteDual
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Finite endpoint-price tests on the actual weighted graph. A common test
captures a large part of any matching whose edges have large true deficits. -/
namespace MatchingPTAS.PriceRound
open Finset
open MatchingPTAS.Price
variable {n : ℕ}

abbrev Grid (W τ : ℝ) := Fin (⌈W/τ⌉₊+1)
abbrev Test (W τ : ℝ) := Grid W τ × Grid W τ

noncomputable def testCount (W τ : ℝ) : ℕ := (⌈W/τ⌉₊+1)^2

theorem testCount_pos (W τ : ℝ) : 0 < testCount W τ := by unfold testCount; positivity

noncomputable def threshold (W τ : ℝ) (i : Grid W τ) : ℝ := min W (i.val*τ)

private noncomputable def up (W τ x : ℝ) (ht : 0 < τ) (hx : x ≤ W) : Grid W τ :=
  ⟨⌈x/τ⌉₊,Nat.lt_succ_of_le (Nat.ceil_mono (div_le_div_of_nonneg_right hx ht.le))⟩

private theorem up_bounds (W τ x : ℝ) (ht : 0 < τ) (hx : x ≤ W) (hx0 : 0 ≤ x) :
    x ≤ threshold W τ (up W τ x ht hx) ∧ threshold W τ (up W τ x ht hx) ≤ x+τ := by
  change x ≤ min W ((⌈x/τ⌉₊:ℝ)*τ) ∧ min W ((⌈x/τ⌉₊:ℝ)*τ) ≤ x+τ
  have hb := Nat.le_ceil (x/τ)
  have hu := Nat.ceil_lt_add_one (div_nonneg hx0 ht.le)
  refine ⟨le_min hx ((div_le_iff₀ ht).1 hb), (min_le_right _ _).trans ?_⟩
  have h := mul_le_mul_of_nonneg_right hu.le ht.le
  rwa [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at h

theorem row_col_sum (side : Fin n → Bool) (p : Fin n → ℝ) (e : Edge n) :
    p (BipartiteDual.row side e)+p (BipartiteDual.col side e)=p e.lo+p e.hi := by
  cases h : side e.lo <;> simp [BipartiteDual.row,BipartiteDual.col,h,add_comm]

/-- The edge's original weight is public. Its two vertices must pass their
respective local upper-price tests. -/
def Pass (W τ : ℝ) (p : Test W τ) (side : Fin n → Bool)
    (w : Edge n → ℝ) (z : Fin n → ℝ) (e : Edge n) : Prop :=
  z (BipartiteDual.row side e) ≤ threshold W τ p.1 ∧
  z (BipartiteDual.col side e) ≤ threshold W τ p.2 ∧
  threshold W τ p.1+threshold W τ p.2+4*τ ≤ w e

noncomputable def classify (W τ : ℝ) (ht : 0 < τ) (side : Fin n → Bool)
    (z : Fin n → ℝ) (hz : InBox W z) (e : Edge n) : Test W τ :=
  (up W τ _ ht (hz (BipartiteDual.row side e)).2,
   up W τ _ ht (hz (BipartiteDual.col side e)).2)

theorem pass_of_large (W τ : ℝ) (ht : 0 < τ) (side : Fin n → Bool)
    (w : Edge n → ℝ) (y z : Fin n → ℝ) (hz : InBox W z)
    (hclose : ∀ v, |z v-y v| ≤ τ) (e : Edge n) (hhigh : 8*τ ≤ deficit w y e) :
    Pass W τ (classify W τ ht side z hz e) side w z e := by
  let l := BipartiteDual.row side e
  let r := BipartiteDual.col side e
  have hl := up_bounds W τ (z l) ht (hz l).2 (hz l).1
  have hr := up_bounds W τ (z r) ht (hz r).2 (hz r).1
  have h := row_col_sum side y e
  change y l + y r = _ at h
  unfold deficit at hhigh
  have hraw : 8*τ ≤ w e-y e.lo-y e.hi := by
    rcases le_max_iff.mp hhigh with hp|hp
    · exact hp
    · linarith
  refine ⟨hl.1,hr.1,?_⟩
  change threshold W τ (up W τ (z l) ht (hz l).2) +
    threshold W τ (up W τ (z r) ht (hz r).2)+4*τ ≤ w e
  linarith only [hl.2,hr.2,(abs_le.mp (hclose l)).2,(abs_le.mp (hclose r)).2,h,hraw]

theorem deficit_of_pass (W τ : ℝ) (p : Test W τ) (side : Fin n → Bool)
    (w : Edge n → ℝ) (y z : Fin n → ℝ) (hclose : ∀ v, |z v-y v| ≤ τ)
    (e : Edge n) (h : Pass W τ p side w z e) : 2*τ ≤ deficit w y e := by
  obtain ⟨hl,hr,hw⟩ := h
  apply le_trans _ (le_max_left _ 0)
  linarith only [hl,hr,hw,(abs_le.mp (hclose (BipartiteDual.row side e))).1,
    (abs_le.mp (hclose (BipartiteDual.col side e))).1,row_col_sum side y e]

/-- The physical edges of one matching assigned to the same price pair form
one matching captured by the corresponding test. -/
theorem exists_grid_matching (W τ : ℝ) (ht : 0 < τ) (side : Fin n → Bool)
    (w : Edge n → ℝ) (y z : Fin n → ℝ) (hz : InBox W z)
    (hclose : ∀ v, |z v-y v| ≤ τ) (D : Finset (Edge n)) (hM : IsMatching D)
    (hhigh : ∀ e ∈ D, 8*τ ≤ deficit w y e) :
    ∃ p : Test W τ, ∃ M ⊆ D, IsMatching M ∧ D.card ≤ testCount W τ*M.card ∧
      ∀ e ∈ M, Pass W τ p side w z e := by
  classical
  let cls := classify W τ ht side z hz
  let size (p : Test W τ) := (D.filter (fun e => cls e = p)).card
  have hcount : ∑ p, size p = D.card := by
    simpa [size] using (sum_fiberwise D cls (fun _ => (1:ℕ)))
  have hT : Fintype.card (Test W τ) = testCount W τ := by simp [testCount,pow_two]
  have hsum : (∑ _p : Test W τ, D.card) ≤ ∑ p : Test W τ, testCount W τ * size p := by
    rw [← mul_sum,hcount]
    simp [hT]
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le (s := (univ : Finset (Test W τ))) univ_nonempty hsum
  refine ⟨p,D.filter (fun e => cls e = p),filter_subset _ _,hM.mono (filter_subset _ _),hp,?_⟩
  intro e he
  obtain ⟨hed,heq⟩ := mem_filter.mp he
  rw [← heq]
  exact pass_of_large W τ ht side w y z hz hclose e (hhigh e hed)

end MatchingPTAS.PriceRound
