import MatchingPTAS.SamplingArchive
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! # Bounded differences for finite independent coordinate groups

A group may itself contain an arbitrary vector of acceptance coins. Only different
groups are independent. Their marginal distributions may differ, and the statistic
can depend arbitrarily on all groups.
-/

noncomputable section
namespace MatchingPTAS.Concentration
open Finset MeasureTheory ProbabilityTheory Real
variable {A : Type*} [Fintype A]

def oneMean (μ : PMF A) (f : A → ℝ) : ℝ := ∑ a, (μ a).toReal * f a

private theorem integral_eq_oneMean [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : PMF A) (f : A → ℝ) : ∫ a, f a ∂μ.toMeasure = oneMean μ f := by
  simp [PMF.integral_eq_sum, oneMean, smul_eq_mul]

private theorem oneMean_mono (μ : PMF A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    oneMean μ f ≤ oneMean μ g := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

private theorem oneMean_const (μ : PMF A) (c : ℝ) : oneMean μ (fun _ => c) = c := by
  let : MeasurableSpace A := ⊤
  rw [← integral_eq_oneMean]; simp

private theorem oneMean_add (μ : PMF A) (f g : A → ℝ) :
    oneMean μ (fun a => f a + g a) = oneMean μ f + oneMean μ g := by
  simp [oneMean, mul_add, Finset.sum_add_distrib]

private theorem oneMean_scale (μ : PMF A) (k : ℝ) (f : A → ℝ) :
    oneMean μ (fun a => k * f a) = k * oneMean μ f := by
  unfold oneMean; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring

private theorem coordinate_hoeffding [Nonempty A] (μ : PMF A) (f : A → ℝ) (c t : ℝ)
    (hc : 0 ≤ c) (h : ∀ x y, f x ≤ f y + c) :
    oneMean μ (fun a => exp (t * (f a - oneMean μ f))) ≤ exp (c^2 * t^2 / 8) := by
  classical
  let : MeasurableSpace A := ⊤
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image (s := (univ : Finset A)) f univ_nonempty
  have hI : ∀ a, f a ∈ Set.Icc (f v) (f v + c) := fun a => ⟨hv a (mem_univ _), h a v⟩
  have hh := (hasSubgaussianMGF_of_mem_Icc (μ := μ.toMeasure)
    (measurable_of_finite f).aemeasurable (Filter.Eventually.of_forall hI)).mgf_le t
  simp only [mgf, integral_eq_oneMean, add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hc] at hh
  convert hh using 2; ring

/-- Iterated expectation with independent, potentially different coordinate laws. -/
def productMean : {n : ℕ} → (Fin n → PMF A) → ((Fin n → A) → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | n+1, μ, f => oneMean (μ 0) (fun a => productMean (fun i : Fin n => μ i.succ)
      (fun z => f (Fin.cons a z)))

/-- Changing coordinate `i` and leaving every other coordinate fixed can increase
`f` by at most `c i`. Quantification over both orders gives the two-sided bound. -/
def BoundedDifferences {n : ℕ} (c : Fin n → ℝ) (f : (Fin n → A) → ℝ) : Prop :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → f x ≤ f y + c i

theorem product_mono {n : ℕ} (μ : Fin n → PMF A) {f g : (Fin n → A) → ℝ}
    (h : ∀ x, f x ≤ g x) : productMean μ f ≤ productMean μ g := by
  induction n with
  | zero => exact h _
  | succ n ih => exact oneMean_mono _ (fun a => ih _ (fun z => h (Fin.cons a z)))

private theorem product_const {n : ℕ} (μ : Fin n → PMF A) (c : ℝ) :
    productMean μ (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [productMean, ih, oneMean_const]

theorem product_add {n : ℕ} (μ : Fin n → PMF A) (f g : (Fin n → A) → ℝ) :
    productMean μ (fun z => f z + g z) = productMean μ f + productMean μ g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [productMean, ih, oneMean_add]

theorem product_scale {n : ℕ} (μ : Fin n → PMF A) (k : ℝ) (f : (Fin n → A) → ℝ) :
    productMean μ (fun z => k * f z) = k * productMean μ f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [productMean, ih, oneMean_scale]

omit [Fintype A] in
private theorem bounded_tail {n : ℕ} (c : Fin (n+1) → ℝ) (f : (Fin (n+1) → A) → ℝ)
    (h : BoundedDifferences c f) (a : A) :
    BoundedDifferences (fun i : Fin n => c i.succ) (fun z => f (Fin.cons a z)) := by
  intro i x y hagree
  apply h i.succ
  intro j hne; cases j using Fin.cases with
  | zero => simp
  | succ k => exact hagree k (fun hk => hne (congrArg Fin.succ hk))

theorem product_sum {I : Type*} [Fintype I] {n : ℕ} (μ : Fin n → PMF A) (f : I → (Fin n → A) → ℝ) :
    productMean μ (fun z => ∑ i, f i z) = ∑ i, productMean μ (f i) := by
  classical
  suffices ∀ S : Finset I, productMean μ (fun z => ∑ i ∈ S, f i z) = ∑ i ∈ S, productMean μ (f i) from this univ
  intro S; induction S using Finset.induction_on with
  | empty => simp [product_const]
  | @insert a S ha ih => simp_rw [Finset.sum_insert ha, product_add, ih]

/-- Factorization characterizing the joint law of the independent coordinate groups. -/
theorem product_test {n : ℕ} (μ : Fin n → PMF A) (g : Fin n → A → ℝ) :
    productMean μ (fun z => ∏ i, g i (z i)) = ∏ i, oneMean (μ i) (g i) := by
  induction n with
  | zero => simp [productMean]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change oneMean (μ 0) (fun a => productMean (fun i : Fin n => μ i.succ)
      (fun z : Fin n → A => ∏ i, g i ((Fin.cons a z : Fin (n+1) → A) i))) = _
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, product_scale,
      ih (fun i : Fin n => μ i.succ) (fun i => g i.succ)]
    conv_lhs => enter [2, x]; rw [mul_comm]
    rw [oneMean_scale, mul_comm]

/-- Tensorized Hoeffding bound with the sharp single-coordinate constant `1/8`. -/
theorem bounded_differences_mgf [Nonempty A] {n : ℕ} (μ : Fin n → PMF A)
    (f : (Fin n → A) → ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : BoundedDifferences c f) (t : ℝ) :
    productMean μ (fun z => exp (t * (f z - productMean μ f))) ≤
      exp ((∑ i, (c i)^2) * t^2 / 8) := by
  induction n with
  | zero => simp [productMean]
  | succ n ih =>
    let ν : Fin n → PMF A := fun i => μ i.succ
    let g (a : A) := productMean ν (fun z => f (Fin.cons a z))
    let m := oneMean (μ 0) g
    let V := ∑ i : Fin n, (c i.succ)^2
    have hg (a b : A) : g a ≤ g b + c 0 := by
      calc
        _ ≤ productMean ν (fun z => f (Fin.cons b z) + c 0) := by
          apply product_mono; intro z; apply h 0
          intro j hj; cases j using Fin.cases with
          | zero => exact False.elim (hj rfl)
          | succ k => simp
        _ = _ := by rw [product_add ν _ (fun _ => c 0), product_const]
    have hhead := coordinate_hoeffding (μ 0) g (c 0) t (hc 0) hg
    have hcond (a : A) : productMean ν (fun z => exp (t * (f (Fin.cons a z) - m))) ≤
        exp (t * (g a - m)) * exp (V*t^2/8) := by
      have hfactor : (fun z => exp (t * (f (Fin.cons a z) - m))) =
          (fun z => exp (t*(g a-m)) * exp (t*(f (Fin.cons a z)-g a))) := by
        funext z; rw [← Real.exp_add]; congr 1; ring
      rw [hfactor, product_scale]
      exact mul_le_mul_of_nonneg_left (ih ν _ _ (fun i => hc i.succ) (bounded_tail c f h a))
        (Real.exp_nonneg _)
    change oneMean (μ 0) (fun a => productMean ν (fun z => exp (t * (f (Fin.cons a z)-m)))) ≤ _
    calc
      _ ≤ oneMean (μ 0) (fun a => exp (V*t^2/8) * exp (t*(g a-m))) :=
        oneMean_mono _ (fun a => (hcond a).trans_eq (mul_comm _ _))
      _ = _ := oneMean_scale _ _ _
      _ ≤ exp (V*t^2/8) * exp ((c 0)^2*t^2/8) := mul_le_mul_of_nonneg_left hhead (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, Fin.sum_univ_succ]; dsimp [V]; congr 1; ring

/-- McDiarmid's one-sided lower tail for arbitrary independent finite groups. -/
theorem bounded_differences_lower [Nonempty A] {n : ℕ} (μ : Fin n → PMF A)
    (f : (Fin n → A) → ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : BoundedDifferences c f) (u : ℝ) (hu : 0 ≤ u) (hV : 0 < ∑ i, (c i)^2) :
    productMean μ (fun z => if f z ≤ productMean μ f - u then 1 else 0) ≤
      exp (-2*u^2/(∑ i, (c i)^2)) := by
  let V := ∑ i, (c i)^2
  let t := -4*u/V
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hV.le
  have hpoint (z : Fin n → A) : (if f z ≤ productMean μ f - u then (1 : ℝ) else 0) ≤
      exp (t*u) * exp (t*(f z - productMean μ f)) := by
    split
    · rename_i hz; rw [← Real.exp_add, Real.one_le_exp_iff]
      have := mul_nonneg_of_nonpos_of_nonpos ht (by linarith : u + (f z - productMean μ f) ≤ 0)
      linarith
    · positivity
  calc
    _ ≤ _ := product_mono μ hpoint
    _ = _ := product_scale μ _ _
    _ ≤ exp (t*u) * exp (V*t^2/8) := mul_le_mul_of_nonneg_left (bounded_differences_mgf μ f c hc h t) (exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; change t * u + V * t ^ 2 / 8 = -2 * u ^ 2 / V; dsimp [t]; field_simp [show V ≠ 0 from hV.ne']; ring

/-- The upper tail, useful for the degree and load tests. -/
theorem bounded_differences_upper [Nonempty A] {n : ℕ} (μ : Fin n → PMF A)
    (f : (Fin n → A) → ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : BoundedDifferences c f) (u : ℝ) (hu : 0 ≤ u) (hV : 0 < ∑ i, (c i)^2) :
    productMean μ (fun z => if productMean μ f + u ≤ f z then 1 else 0) ≤
      exp (-2*u^2/(∑ i, (c i)^2)) := by
  have hneg : BoundedDifferences c (fun z => -f z) := by
    intro i x y hagree
    have hh := h i y x (fun j hji => (hagree j hji).symm); linarith
  have hmean : productMean μ (fun z => -f z) = -productMean μ f := by
    simpa using product_scale μ (-1) f
  have hh := bounded_differences_lower μ _ c hc hneg u hu hV
  rw [hmean] at hh
  convert hh using 2; funext z; apply if_congr _ rfl rfl; constructor <;> intro hz <;> linarith

/-- Two-sided concentration for an arbitrary statistic of finite independent coordinates. -/
theorem bounded_differences_abs [Nonempty A] {n : ℕ} (μ : Fin n → PMF A)
    (f : (Fin n → A) → ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : BoundedDifferences c f) (u : ℝ) (hu : 0 ≤ u) (hV : 0 < ∑ i, (c i)^2) :
    productMean μ (fun z => if u ≤ |f z - productMean μ f| then 1 else 0) ≤
      2 * exp (-2*u^2/(∑ i, (c i)^2)) := by
  let l (z : Fin n → A) : ℝ := if f z ≤ productMean μ f - u then 1 else 0
  let r (z : Fin n → A) : ℝ := if productMean μ f + u ≤ f z then 1 else 0
  calc
    _ ≤ productMean μ (fun z => l z + r z) := by
      apply product_mono; intro z; simp only [l, r, le_abs']; split_ifs <;> grind
    _ = _ := product_add μ l r
    _ ≤ _ := by have hl := bounded_differences_lower μ f c hc h u hu hV
                have hr := bounded_differences_upper μ f c hc h u hu hV
                change productMean μ l + productMean μ r ≤ _
                change productMean μ l ≤ _ at hl; change productMean μ r ≤ _ at hr; linarith

section Physical
variable {n k : ℕ}

/-- Group `owner e` decides retention of physical edge `e`, on the eligible suffix `S`. -/
def decodeGroup (S : Finset (Edge n)) (owner : Edge n → Fin k)
    (z : Fin k → Edge n → Bool) (e : Edge n) : Bool := if e ∈ S then z (owner e) e else false

def groupRank (S : Finset (Edge n)) (owner : Edge n → Fin k) (z : Fin k → Edge n → Bool) : ℝ :=
  Sampling.archiveRank (decodeGroup S owner z)

/-- Changing one cover vertex's entire vector of physical coins has sensitivity one. -/
theorem groupRank_differences (S : Finset (Edge n)) (owner : Edge n → Fin k) (cover : Fin k → Fin n)
    (hcover : ∀ e ∈ S, e.Incident (cover (owner e))) :
    BoundedDifferences (fun _ => 1) (groupRank S owner) := by
  intro i x y hxy
  have hh := Sampling.archiveRank_change_one_vertex (decodeGroup S owner x) (decodeGroup S owner y) (cover i)
  have hagree : ∀ e, ¬e.Incident (cover i) → decodeGroup S owner x e = decodeGroup S owner y e := by
    intro e hne; by_cases he : e ∈ S
    · have hi : owner e ≠ i := fun eq => hne (eq ▸ hcover e he)
      simpa [decodeGroup, he] using congrFun (hxy (owner e) hi) e
    · simp [decodeGroup, he]
  change (Sampling.archiveRank (decodeGroup S owner x) : ℝ) ≤ (Sampling.archiveRank (decodeGroup S owner y) : ℝ) + 1
  exact_mod_cast hh hagree

/-- The archive-rank tail around its own mean, measured in `k` independent cover groups.
This admits arbitrary dependence within a group. -/
theorem archive_group_tail (S : Finset (Edge n)) (owner : Edge n → Fin k) (cover : Fin k → Fin n)
    (hcover : ∀ e ∈ S, e.Incident (cover (owner e))) (μ : Fin k → PMF (Edge n → Bool))
    (hk : 0 < k) (u : ℝ) (hu : 0 ≤ u) :
    productMean μ (fun z => if groupRank S owner z ≤ productMean μ (groupRank S owner) - u then 1 else 0) ≤
      exp (-2*u^2/k) := by
  have hV : (0:ℝ) < ∑ _ : Fin k, (1:ℝ)^2 := by simpa using (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  simpa using bounded_differences_lower μ _ (fun _ => 1) (fun _ => by norm_num)
    (groupRank_differences S owner cover hcover) u hu hV

end Physical
end MatchingPTAS.Concentration
