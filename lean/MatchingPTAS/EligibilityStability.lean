import MatchingPTAS.PatternTruncation
import MatchingPTAS.BallCharge
import MatchingPTAS.PriceRoundDetection
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt

/-! Stability of a bounded-radius eligibility rule when vertices are deleted
and the original degree cutoff is recomputed on the remaining graph. -/
namespace MatchingPTAS.EligibilityStability
open Finset LocalPatterns PriceRound
variable {n : ℕ}

private theorem next_ball {H : Finset (Edge n)} {v u : Fin n} {r : ℕ} (hu : u ∈ ball H v r)
    {e : Edge n} (he : e ∈ H) (inc : e.Incident u) {x : Fin n} (hx : e.Incident x) :
    x ∈ ball H v (r+1) := (mem_ball_succ _ _ _ _).mpr (Or.inr ⟨u,hu,e,he,inc,hx⟩)

theorem trim_view_after_deletion (H : Finset (Edge n)) (Z : Finset (Fin n)) (v : Fin n) (R d : ℕ)
    (far : Disjoint (ball H v (R+2)) Z) :
    view (trim H d) v R = view (trim (clear Z H) d) v R := by
  classical
  let H' := clear Z H
  let A := trim H d
  let B := trim H' d
  have hH : H' ⊆ H := filter_subset _ _
  have hA : A ⊆ H := filter_subset _ _
  have hB' : B ⊆ H' := filter_subset _ _
  have hB := hB'.trans hH
  have safe {x} (hx : x ∈ ball H v (R+2)) : x ∉ Z := fun hz => disjoint_left.mp far hx hz
  have edgeSafe {x} (hx : x ∈ ball H v (R+1)) {e} (he : e ∈ H) (ex : e.Incident x) : e ∈ H' :=
    mem_filter.mpr ⟨he,safe (next_ball hx he ex (.inl rfl)),safe (next_ball hx he ex (.inr rfl))⟩
  have sameDegree {x} (hx : x ∈ ball H v (R+1)) : incident H' x=incident H x := by
    ext e
    constructor <;> intro he <;> obtain ⟨hh,inc⟩ := mem_filter.mp he
    · exact mem_filter.mpr ⟨hH hh,inc⟩
    · exact mem_filter.mpr ⟨edgeSafe hx hh inc,inc⟩
  have sameEdge {x} (hx : x ∈ ball H v R) {e} (ex : e.Incident x) : e ∈ A ↔ e ∈ B := by
    by_cases he : e ∈ H
    · have h₁ := sameDegree (next_ball hx he ex (.inl rfl))
      have h₂ := sameDegree (next_ball hx he ex (.inr rfl))
      have h := edgeSafe (ball_grows _ _ (Nat.le_succ _) hx) he ex
      simp only [A,B,trim,mem_filter,he,h,true_and,h₁,h₂]
    · exact ⟨fun h => (he (hA h)).elim,fun h => (he (hB h)).elim⟩
  have sameBall (r : ℕ) (hr : r ≤ R) : ball A v r=ball B v r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have prev := ih (by omega)
      ext u
      simp only [mem_ball_succ,prev]
      apply or_congr Iff.rfl
      apply exists_congr; intro x
      apply and_congr_right; intro hx
      have hx' := ball_grows H v (show r ≤ R by omega) (ball_sub hB v r hx)
      constructor <;> rintro ⟨e,he,inc₁,inc₂⟩
      · exact ⟨e,(sameEdge hx' inc₁).mp he,inc₁,inc₂⟩
      · exact ⟨e,(sameEdge hx' inc₁).mpr he,inc₁,inc₂⟩
  change view A v R=view B v R
  ext e
  simp only [view,mem_filter,sameBall R (le_refl _)]
  constructor <;> rintro ⟨he,hl,hr⟩
  · exact ⟨(sameEdge (ball_sub hB v R hl) (.inl rfl)).mp he,hl,hr⟩
  · exact ⟨(sameEdge (ball_sub hB v R hl) (.inl rfl)).mpr he,hl,hr⟩

noncomputable def eligible (rule : Fin n → Finset (Edge n) → Bool)
    (H : Finset (Edge n)) (R d : ℕ) : Finset (Fin n) :=
  univ.filter (fun v => rule v (view (trim H d) v R))

def damage (Z F F' : Finset (Fin n)) := Z ∪ ((F \ F') ∪ (F' \ F))

theorem outside_damage {Z F F' : Finset (Fin n)} {v : Fin n} (far : v ∉ damage Z F F') :
    v ∉ Z ∧ (v ∈ F ↔ v ∈ F') := by
  simp only [damage,mem_union,mem_sdiff] at far
  tauto

theorem damage_sub (rule : Fin n → Finset (Edge n) → Bool)
    (H : Finset (Edge n)) (Z : Finset (Fin n)) (R d : ℕ) :
    damage Z (eligible rule H R d) (eligible rule (clear Z H) R d) ⊆ Z.biUnion (fun z => ball H z (R+2)) := by
  intro v hv
  by_contra absent
  have far : Disjoint (ball H v (R+2)) Z := disjoint_left.mpr (fun z hball hz =>
    absent (mem_biUnion.mpr ⟨z,hz,ball_symm _ hball⟩))
  have hnot : v ∉ Z := fun h => absent (mem_biUnion.mpr ⟨v,h,root_in_ball H v _⟩)
  have eq := trim_view_after_deletion H Z v R d far
  simp only [damage,mem_union,mem_sdiff,eligible,mem_filter,mem_univ,true_and,eq] at hv
  tauto

theorem reapply_old_censor (H K : Finset (Edge n)) (X Z : Finset (Fin n)) (hk : H ⊆ K) :
    clear X (H ∩ clear Z K)=clear Z (clear X H) := by
  ext e
  simp only [clear,mem_filter,mem_inter]
  exact ⟨fun ⟨⟨h,hkz,zl,zr⟩,xl,xr⟩ => ⟨⟨h,xl,xr⟩,zl,zr⟩,
    fun ⟨⟨h,xl,xr⟩,zl,zr⟩ => ⟨⟨h,hk h,zl,zr⟩,xl,xr⟩⟩

/-- A completely deterministic estimate, simultaneous over every later set
Z, so the choice of deletions may depend on all the sampled observations. -/
theorem damage_bound (rule : Fin n → Finset (Edge n) → Bool)
    (H : Finset (Edge n)) (Z : Finset (Fin n)) (R d : ℕ) (ξ C r : ℝ)
    (hξ : 0 ≤ ξ) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (small : (Z.card:ℝ) ≤ ξ*r)
    (moment : ((∑ v, ((ball H v (R+2)).card-1)^2 : ℕ):ℝ) ≤ C*r) :
    ((damage Z (eligible rule H R d) (eligible rule (clear Z H) R d)).card:ℝ) ≤ (ξ+Real.sqrt (ξ*C))*r := by
  let q (v : Fin n) := (ball H v (R+2)).card-1
  have pos (v : Fin n) : 0 < (ball H v (R+2)).card := card_pos.mpr ⟨v,root_in_ball H v _⟩
  have bound := (card_le_card (damage_sub rule H Z R d)).trans card_biUnion_le
  have hcard (v : Fin n) : (ball H v (R+2)).card = 1+q v := by dsimp [q]; have := pos v; omega
  simp_rw [hcard] at bound
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at bound
  have sq : (∑ v ∈ Z, q v)^2 ≤ Z.card*(∑ v, (q v)^2) := by
    apply (sq_sum_le_card_mul_sum_sq (s:=Z) (f:=q)).trans
    apply Nat.mul_le_mul_left
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have realSq : (((∑ v ∈ Z, q v):ℕ):ℝ)^2 ≤ (Z.card:ℝ)*(∑ v, (q v)^2 : ℕ) := by exact_mod_cast sq
  have realProd := mul_le_mul small moment (by positivity) (mul_nonneg hξ hr)
  have sqRoot : Real.sqrt (ξ*C)*r ≥ ((∑ v ∈ Z, q v : ℕ):ℝ) := by
    have hx := Real.sq_sqrt (mul_nonneg hξ hC)
    have hy : 0 ≤ Real.sqrt (ξ*C)*r := mul_nonneg (Real.sqrt_nonneg _) hr
    apply le_of_sq_le_sq _ hy
    calc
      _ ≤ _ := realSq
      _ ≤ (ξ*r)*(C*r) := realProd
      _ = _ := by rw [mul_pow,hx]; ring
  have realBound : ((damage Z (eligible rule H R d) (eligible rule (clear Z H) R d)).card:ℝ)
      ≤ Z.card+((∑ v ∈ Z, q v : ℕ):ℝ) := by exact_mod_cast bound
  linarith only [realBound,small,sqRoot]

end MatchingPTAS.EligibilityStability
