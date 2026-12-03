import MatchingPTAS.Model
import Mathlib.Data.Rat.Cast.CharZero
import MatchingPTAS.WeightClasses
import MatchingPTAS.WeightMerge

/-! The paper's signed weight-band merge on the model's simple edges, with
the original rational weights and a computed sorting order. -/
namespace MatchingPTAS.WeightModel
open Finset
noncomputable section
variable {n : ℕ}

def ends (e : Edge n) : Finset (Fin n) := {e.lo,e.hi}

theorem mem_ends (v : Fin n) (e : Edge n) : v ∈ ends e ↔ e.Incident v := by
  simp [ends, Edge.Incident]

theorem matching_iff (s : Finset (Edge n)) :
    WeightMerge.IsMatching ends s ↔ IsMatching s := by
  constructor
  · intro h v e he f hf hev hfv
    by_contra hn
    exact Finset.disjoint_left.mp (h e he f hf hn) ((mem_ends v e).2 hev) ((mem_ends v f).2 hfv)
  · intro h e he f hf hn
    apply Finset.disjoint_left.mpr
    intro v hev hfv
    exact hn (h v e he f hf ((mem_ends v e).1 hev) ((mem_ends v f).1 hfv))

/-- Classification can be computed on the rational weight directly. -/
theorem rat_log_cast {b : ℕ} (hb : 1 < b) (q : ℚ) : Int.log b (q:ℝ) = Int.log b q := by
  by_cases hq : 0 < q
  · have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
    have hlo : (b:ℝ)^(Int.log b q) ≤ (q:ℝ) := by
      simpa only [Rat.cast_zpow, Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).2 (Int.zpow_log_le_self hb hq)
    have hhi : (q:ℝ) < (b:ℝ)^(Int.log b q+1) := by
      simpa only [Rat.cast_zpow, Rat.cast_natCast] using
        (Rat.cast_lt (K := ℝ)).2 (Int.lt_zpow_succ_log_self hb q)
    have h₁ := (Int.zpow_le_iff_le_log hb hqR).1 hlo
    have h₂ := (Int.lt_zpow_iff_log_lt hb hqR).1 hhi
    omega
  · have h₁ : q ≤ 0 := le_of_not_gt hq
    have h₂ : (q:ℝ) ≤ 0 := by exact_mod_cast h₁
    rw [Int.log_of_right_le_zero b h₁,Int.log_of_right_le_zero b h₂]

/-- Evaluate the signed block number from the original rational weight. -/
def blockId (b : ℕ) (offset : ℤ) (w : Edge n → ℚ) (e : Edge n) : ℤ :=
  WeightClasses.block b offset (Int.log b (w e))

private def minimum (f : Edge n → ℤ) : List (Edge n) → ℤ
  | [] => 0
  | x::xs => min (f x) (minimum f xs)

private theorem minimum_le (f : Edge n → ℤ) (xs : List (Edge n)) :
    ∀ x ∈ xs, minimum f xs ≤ f x := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih x hx)

private def rankIn (f : Edge n → ℤ) (xs : List (Edge n)) (e : Edge n) : ℕ :=
  (f e-minimum f xs).toNat

private def sorted (f : Edge n → ℕ) (xs : List (Edge n)) :=
  xs.mergeSort (fun a b => decide (f a ≤ f b))

private theorem sorted_set (f : Edge n → ℕ) (xs : List (Edge n)) :
    (sorted f xs).toFinset = xs.toFinset := by
  ext e
  simp [sorted]

private theorem sorted_ranks (f : Edge n → ℕ) (xs : List (Edge n)) :
    (sorted f xs).Pairwise (fun a b => f a ≤ f b) := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (f a ≤ f b))
    (by intro a b c ha hb; simpa using (le_trans (of_decide_eq_true ha) (of_decide_eq_true hb)))
    (by intro a b; simp [le_total]) xs
  simpa [sorted] using h

/-- Combine the edge lists returned by the retained blocks. The caller
may concatenate or permute the lists in any order. -/
def merge (b : ℕ) (offset : ℤ) (w : Edge n → ℚ) (xs : List (Edge n)) : Finset (Edge n) :=
  WeightMerge.greedy ends (sorted (rankIn (blockId b offset w) xs) xs)

/-- The merged output is an actual matching of original edges. For the
true weight classes, the total weight of the block output edges is at
most 1+2/(b-1) times its original rational weight. -/
theorem merge_spec {b : ℕ} (hb : 1 < b) (offset : ℤ) (w : Edge n → ℚ)
    (xs : List (Edge n)) (hpos : ∀ e ∈ xs, 0 < w e)
    (hkeep : ∀ e ∈ xs, WeightClasses.kept b offset (Int.log b (w e : ℝ)))
    (hmatch : ∀ j : ℤ, IsMatching (xs.toFinset.filter (fun e => blockId b offset w e = j))) :
    Feasible xs.toFinset (merge b offset w xs) ∧
    weight w xs.toFinset ≤ (1+2/((b:ℚ)-1))*weight w (merge b offset w xs) := by
  classical
  let f := blockId b offset w
  let rank := rankIn f xs
  let ys := sorted rank xs
  let S := WeightMerge.greedy ends ys
  have hset : ys.toFinset=xs.toFinset := sorted_set _ _
  have hsub : S ⊆ xs.toFinset := hset ▸ WeightMerge.greedy_sub ends ys
  refine ⟨⟨hsub, (matching_iff S).1 (WeightMerge.greedy_matching ends ys)⟩, ?_⟩
  have hv (a : Edge n) (ha : a ∈ ys.toFinset) : a ∈ xs :=
    List.mem_toFinset.mp (hset ▸ ha)
  have hmin (a : Edge n) (ha : a ∈ ys.toFinset) := minimum_le f xs a (hv a ha)
  have hclasses (a : Edge n) : f a = WeightClasses.block b offset (Int.log b (w a:ℝ)) := by
    rw [rat_log_cast hb]; rfl
  have hrank (a : Edge n) (ha : a ∈ ys.toFinset) :
      (rank a : ℤ) = f a-minimum f xs := Int.toNat_of_nonneg (by have := hmin a ha; omega)
  have hm (j : ℕ) : WeightMerge.IsMatching ends (ys.toFinset.filter (fun e => rank e = j)) := by
    apply (matching_iff _).2
    apply MatchingPTAS.IsMatching.mono (hmatch (minimum f xs+j))
    intro e he
    obtain ⟨heY,heJ⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨hset ▸ heY, ?_⟩
    change f e=minimum f xs+j
    have := hrank e heY
    omega
  have hbR : 1 < (b:ℝ) := by exact_mod_cast hb
  have hw := WeightMerge.merge_weight_bound ends rank (fun e => (w e:ℝ)) (b:ℝ) hbR ys
    (sorted_ranks _ _) (fun e he => by exact_mod_cast (hpos e (hv e he)).le)
    (fun e _ => by simp [ends, e.lt.ne]) hm (by
      intro e he g hg hrg
      have hfg : f e < f g := by have := hrank e he; have := hrank g hg; omega
      have H := WeightClasses.separated hb offset (minimum f xs)
        (by exact_mod_cast hpos e (hv e he)) (by exact_mod_cast hpos g (hv g hg))
        (hkeep e (hv e he)) (hkeep g (hv g hg)) (by rw [← hclasses]; exact hmin e he)
        (by rw [← hclasses, ← hclasses]; exact hfg)
      simpa only [rank, rankIn, hclasses] using H)
  have hsum := Finset.sum_sdiff (f := fun e => (w e:ℝ)) (WeightMerge.greedy_sub ends ys)
  have result : (∑ e ∈ xs.toFinset, (w e : ℝ)) ≤
      (1+2/((b:ℝ)-1))*(∑ e ∈ S, (w e:ℝ)) := by
    rw [← hset]
    rw [← hsum, add_mul, one_mul]
    linarith only [hw]
  change weight w xs.toFinset ≤ (1+2/((b:ℚ)-1)) * weight w S
  unfold weight
  apply (Rat.cast_le (K := ℝ)).mp
  have castSum (A : Finset (Edge n)) : ((∑ e ∈ A, w e : ℚ):ℝ) = ∑ e ∈ A, (w e:ℝ) :=
    map_sum (Rat.castHom ℝ) w A
  push_cast
  rw [castSum, castSum]
  exact result

end
end MatchingPTAS.WeightModel
