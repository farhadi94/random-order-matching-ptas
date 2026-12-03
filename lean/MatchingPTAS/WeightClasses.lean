import Mathlib.Data.Int.Log
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Weight classes and the deterministic arithmetic of the PTAS.
Signed logarithms cover weights both above and below one. -/
namespace MatchingPTAS.WeightClasses
open Finset
noncomputable section

def block (b : ℕ) (offset j : ℤ) : ℤ := (j - offset) / b

def kept (b : ℕ) (offset j : ℤ) : Prop := (j - offset) % b ≠ 0

/-- A retained class lies between two consecutive omitted classes. -/
theorem block_bounds {b : ℕ} (hb : 1 < b) (offset j : ℤ) (hk : kept b offset j) :
    offset + (b:ℤ)*block b offset j + 1 ≤ j ∧ j < offset + (b:ℤ)*(block b offset j + 1) := by
  have hbp : 0 < (b:ℤ) := by exact_mod_cast (show 0 < b by omega)
  have ha := Int.emod_nonneg (j-offset) (ne_of_gt hbp)
  have hi := Int.emod_lt_of_pos (j-offset) hbp
  have he := Int.emod_add_mul_ediv (j-offset) b
  unfold kept at hk
  unfold block
  rw [mul_add,mul_one]
  omega

/-- Combinatorial spacing of the class indices. One skipped class is sufficient
to buy a factor of b for each lower block, even if both class labels are negative. -/
theorem index_gap {b : ℕ} (hb : 1 < b) (offset j k : ℤ)
    (hj : kept b offset j) (hk : kept b offset k)
    (hjk : block b offset j < block b offset k) :
    j + 1 + (block b offset k - block b offset j) ≤ k := by
  obtain ⟨_,hju⟩ := block_bounds hb offset j hj
  obtain ⟨hkl,_⟩ := block_bounds hb offset k hk
  have hbase : 0 ≤ (b:ℤ)-1 := by omega
  have hd : 0 ≤ block b offset k - block b offset j - 1 := by omega
  nlinarith [mul_nonneg hbase hd]

/-- A real weight lies in the class indexed by its integer logarithm. -/
theorem class_bounds {b : ℕ} (hb : 1 < b) {w : ℝ} (hw : 0 < w) :
    (b:ℝ)^(Int.log b w) ≤ w ∧ w < (b:ℝ)^(Int.log b w + 1) :=
  ⟨Int.zpow_log_le_self hb hw,Int.lt_zpow_succ_log_self hb w⟩

/-- The paper's signed classes imply the real-valued ratio required by
the greedy merge. The natural labels may be shifted above any common lower bound. -/
theorem separated {b : ℕ} (hb : 1 < b) (offset base : ℤ) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hku : kept b offset (Int.log b u)) (hkv : kept b offset (Int.log b v))
    (hbase : base ≤ block b offset (Int.log b u))
    (horder : block b offset (Int.log b u) < block b offset (Int.log b v)) :
    u ≤ v * (1 / (b:ℝ)^((block b offset (Int.log b v)-base).toNat -
      (block b offset (Int.log b u)-base).toNat)) := by
  let t := (block b offset (Int.log b v)-base).toNat -
    (block b offset (Int.log b u)-base).toNat
  have ht : (t:ℤ) = block b offset (Int.log b v)-block b offset (Int.log b u) := by
    dsimp [t]
    omega
  have hx : (1:ℝ) < b := by exact_mod_cast hb
  have hb0 : 0 < (b:ℝ) := by linarith
  have hj := index_gap hb offset _ _ hku hkv horder
  have hpow : 0 < (b:ℝ)^t := pow_pos hb0 _
  change u ≤ v*(1/(b:ℝ)^t)
  rw [mul_one_div, le_div_iff₀ hpow]
  calc
    u*(b:ℝ)^t ≤ ((b:ℝ)^(Int.log b u+1))*(b:ℝ)^t :=
      mul_le_mul_of_nonneg_right (class_bounds hb hu).2.le hpow.le
    _ = (b:ℝ)^(Int.log b u+1+(t:ℤ)) := by rw [zpow_add₀ hb0.ne' (Int.log b u+1) (t:ℤ), zpow_natCast]
    _ ≤ (b:ℝ)^(Int.log b v) := zpow_le_zpow_right₀ hx.le (by rw [ht]; exact hj)
    _ ≤ v := (class_bounds hb hv).1


/-- Actual positive weight range of a retained block. -/
theorem real_block_range {b : ℕ} (hb : 1 < b) (offset : ℤ) {w : ℝ}
    (hw : 0 < w) (hk : kept b offset (Int.log b w)) :
    let a := (b:ℝ)^(offset+(b:ℤ)*block b offset (Int.log b w)+1)
    a ≤ w ∧ w < a*(b:ℝ)^(b-1) := by
  dsimp only
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have hb0 : (b:ℝ) ≠ 0 := by linarith
  obtain ⟨hlo,hhi⟩ := block_bounds hb offset _ hk
  refine ⟨(zpow_le_zpow_right₀ hb'.le hlo).trans (class_bounds hb hw).1, ?_⟩
  apply lt_of_lt_of_le (class_bounds hb hw).2
  rw [← zpow_natCast (b:ℝ) (b-1), ← zpow_add₀ hb0]
  apply zpow_le_zpow_right₀ hb'.le
  have ht : ((b-1:ℕ):ℤ) = (b:ℤ)-1 := by omega
  rw [ht]
  rw [mul_add,mul_one] at hhi
  omega

/-- Actual rational-step floor rounding interpreted over the reals. -/
theorem floor_rounding {b : ℕ} (hb : 1 < b) {a w : ℝ} (ha : 0 < a)
    (hlo : a ≤ w) (hhi : w < a*(b:ℝ)^(b-1)) :
    let k := ⌊(b:ℝ)*w/a⌋₊
    (b ≤ k ∧ k < b^b) ∧
    ((1-1/(b:ℝ))*w ≤ (k:ℝ)*a/b ∧ (k:ℝ)*a/b ≤ w) := by
  dsimp only
  let x : ℝ := (b:ℝ)*w/a
  have hw := ha.trans_le hlo
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hdown := Nat.floor_le hx
  have hup := Nat.lt_floor_add_one x
  have heq : x*a=(b:ℝ)*w := by dsimp [x]; field_simp
  have hc : (b:ℝ) ≤ x := by
    dsimp [x]
    exact (le_div_iff₀ ha).2 (mul_le_mul_of_nonneg_left hlo hb0.le)
  have hgrid : x < (b:ℝ)^b := by
    dsimp [x]
    apply (div_lt_iff₀ ha).2
    have hm := mul_lt_mul_of_pos_left hhi hb0
    calc
      (b:ℝ)*w < (b:ℝ)*(a*(b:ℝ)^(b-1)) := hm
      _ = ((b:ℝ)^(b-1)*(b:ℝ))*a := by ring
      _ = _ := by rw [← pow_succ, show b-1+1=b by omega]
  refine ⟨⟨Nat.le_floor hc, (Nat.floor_lt hx).2 (by exact_mod_cast hgrid)⟩, ?_, ?_⟩
  · apply (le_div_iff₀ hb0).2
    have ht := mul_lt_mul_of_pos_right hup ha
    have hid : (1-1/(b:ℝ))*w*b = (b:ℝ)*w-w := by field_simp
    rw [hid]
    nlinarith
  · apply (div_le_iff₀ hb0).2
    have ht := mul_le_mul_of_nonneg_right hdown ha.le
    nlinarith

def residue (b : ℕ) (hb : 0 < b) (j : ℤ) : Fin b :=
  ⟨(j % (b:ℤ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ (by omega))).2
    (Int.emod_lt_of_pos _ (by omega))⟩

theorem kept_iff {b : ℕ} (hb : 0 < b) (i : Fin b) (j : ℤ) :
    kept b (i.val:ℤ) j ↔ residue b hb j ≠ i := by
  unfold kept
  apply not_congr
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ i.val) (by exact_mod_cast i.isLt)]
  have hr : ((residue b hb j).val:ℤ) = j % (b:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [← hr]
  constructor
  · intro h
    apply Fin.ext
    exact_mod_cast h
  · intro h
    rw [h]

/-- Averaging on the true residue classes of a comparison edge set. -/
theorem light_offset {E : Type*} {b : ℕ} (hb : 0 < b)
    (P : Finset E) (weight : E → ℝ) :
    ∃ i : Fin b, (b:ℝ)*(∑ e ∈ P with residue b hb (Int.log b (weight e)) = i, weight e)
       ≤ ∑ e ∈ P, weight e := by
  classical
  let which := fun e => residue b hb (Int.log b (weight e))
  let bucket := fun i => ∑ e ∈ P with which e = i, weight e
  have hsum : ∑ i, bucket i = ∑ e ∈ P, weight e := sum_fiberwise P which weight
  have hs : (∑ i : Fin b, (b:ℝ)*bucket i) ≤ ∑ _i : Fin b, ∑ e ∈ P, weight e := by
    rw [← mul_sum,hsum]
    simp
  obtain ⟨i,_,H⟩ := exists_le_of_sum_le (show (univ : Finset (Fin b)).Nonempty from
    ⟨⟨0,hb⟩,mem_univ _⟩) hs
  exact ⟨i,H⟩

/-- Quantitative combination in the paper, with the slightly stronger
loss 10/b. The algorithm uses b ≥ 20/ε. -/
theorem final_factor {b : ℝ} (hb : 20 ≤ b) :
    1 - 10/b ≤ ((1-5/b)*(1-1/b)*(1-2/b))/(1+2/(b-1)) := by
  let x := 1/b
  have hbp : 0 < b := by linarith
  have hsub : 0 < b-1 := by linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1/20 := by
    dsimp [x]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have ha : (1-5*x)*(1-x) ≥ 1-6*x := by nlinarith [sq_nonneg x]
  have hc : (1-5*x)*(1-x)*(1-2*x) ≥ 1-8*x := by
    have H := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1-2*x by linarith)
    nlinarith [sq_nonneg x]
  have hd : (1-2*x)*(1+2/(b-1)) ≤ 1 := by
    dsimp [x]
    field_simp [hbp.ne',hsub.ne']
    nlinarith
  have hfac : 0 < 1+2/(b-1) := by positivity
  have hnum : (1-10*x)*(1+2/(b-1)) ≤ 1-8*x := by
    have HA : 1-10*x ≤ (1-8*x)*(1-2*x) := by nlinarith [sq_nonneg x]
    calc
      _ ≤ ((1-8*x)*(1-2*x))*(1+2/(b-1)) := mul_le_mul_of_nonneg_right HA hfac.le
      _ = (1-8*x)*((1-2*x)*(1+2/(b-1))) := by ring
      _ ≤ (1-8*x)*1 := mul_le_mul_of_nonneg_left hd (by linarith)
      _ = _ := by ring
  have ht := (le_div_iff₀ hfac).2 (hnum.trans hc)
  dsimp [x] at ht
  simpa only [div_eq_mul_inv,one_mul,mul_assoc] using ht

end
end MatchingPTAS.WeightClasses
