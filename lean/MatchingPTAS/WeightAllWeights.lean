import MatchingPTAS.WeightBlockProbability
import MatchingPTAS.WeightArchiveLabels
import MatchingPTAS.WeightOperationalBuffer
import MatchingPTAS.UnknownLengthGuarantee

/-! Compose the unknown-length wrapper and the live-band reduction.
Only the given-horizon approximation on physical positive integer inputs
remains as an algorithmic hypothesis. -/
namespace MatchingPTAS.WeightBlocks
open Finset UnknownLength
variable {n b : ℕ}

abbrev IntegerInput (G : GraphInput n) (W : ℕ) :=
  ∀ e ∈ G.edges, ∃ z : ℕ, G.w e=z ∧ 1≤z ∧ z≤W

theorem sub_integer (G B : GraphInput n) (sub : B.records ⊆ G.records) (same : B.w=G.w)
    (W : ℕ) (bound : IntegerInput G W) : IntegerInput B W := by
  intro e he
  let x : Record n := ⟨e,B.w e,B.positive e he⟩
  have hx := (G.mem_records x).mp (sub ((B.mem_records x).mpr ⟨he,rfl⟩))
  rw [same];exact bound e hx.1

theorem from_fixed_horizons (G : GraphInput n) (hb : 20≤b) (δ₀ δ₁ : ℝ)
    (h₀ : 0≤δ₀) (h₁ : 0<δ₁) (A : ℕ → Labeled n)
    (fixed : ∀ B : GraphInput n, IntegerInput B (b^b) →
      1-δ₀ ≤ ((A B.edges.card).core.successProbability B (1-(1-1/(b:ℝ))^2)).toReal) :
    let η := 1/(b:ℝ)
    let W := ((b^b:ℕ):ℝ)
    let factor := 1+η/W
    let hf : 1<factor := by
      have _h : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
      dsimp only [factor,η,W]; apply lt_add_of_pos_right; push_cast; positivity
    let bank := labeledUnknown A factor hf (quota n η W δ₁)
    1-(b*(b+Nat.log b n+1):ℕ)*(δ₀+δ₁) ≤
      ((machine b (by omega) bank).successProbability G (11/(b:ℝ))).toReal := by
  let η := 1/(b:ℝ)
  let W := ((b^b:ℕ):ℝ)
  have hbR : 20 ≤ (b:ℝ) := by exact_mod_cast hb
  have pos : (0:ℝ)<b := by linarith
  have hW : 1 ≤ W := by dsimp only [W]; exact_mod_cast Nat.one_le_pow _ _ (by omega : 0<b)
  have he : 0<η := div_pos (by norm_num) pos
  have small : η≤1 := (div_le_iff₀ pos).mpr (by linarith)
  apply arbitrary_weight_all_vertices _ G hb _ (add_nonneg h₀ h₁.le)
  intro B bound
  have hi (e) (he : e ∈ B.edges) : 1 ≤ B.w e := by
    obtain ⟨k,eq,unit,_⟩ := bound e he; rw [eq]; exact_mod_cast unit
  have cap (e) (he : e ∈ B.edges) : (B.w e:ℝ) ≤ W := by
    obtain ⟨k,eq,_,le⟩ := bound e he; rw [eq]; dsimp only [W]; exact_mod_cast le
  have H := UnknownLength.one_pass_success B η W δ₀ δ₁ he small hW h₀ h₁ hi cap (fun N => (A N).core)
    (fun B' hsub hw => fixed B' (sub_integer B B' hsub hw (b^b) bound))
  dsimp only at H ⊢
  rw [labeledUnknown_core]
  rw [show 5/(b:ℝ)=5*η by dsimp [η];ring,show 1-(δ₀+δ₁)=1-δ₀-δ₁ by ring]
  exact H

theorem success_monotone (A : OnePass n) (G : GraphInput n) (e f : ℝ) (le : e≤f) :
    (A.successProbability G e).toReal ≤ (A.successProbability G f).toReal := by
  have pos : (0:ℝ) ≤ (optimumWeight G.edges G.w:ℝ) := by
    exact_mod_cast sum_nonneg (s:=optimumMatching G.edges G.w) (f:=G.w)
      (fun a ha => (G.positive a ((optimumMatching_spec G.edges G.w).1.1 ha)).le)
  unfold OnePass.successProbability
  apply ENNReal.toReal_mono
  · rw [PMF.toOuterMeasure_apply]; exact (A.output G).tsum_coe_indicator_ne_top _
  · apply (A.output G).toOuterMeasure.mono
    intro M h; exact ⟨h.1,(mul_le_mul_of_nonneg_right (sub_le_sub_left le 1) pos).trans h.2⟩

/-- An explicit requested accuracy and confidence, assuming only the
bounded-integer unknown-length approximation and its retained-label interface. -/
theorem requested_accuracy (G : GraphInput n) (ε δ : ℝ) (he : 0<ε) (hd : 0≤δ) :
    let b := max 20 ⌈11/ε⌉₊
    let N := b*(b+Nat.log b n+1)
    ∀ A : Labeled n, (∀ B : GraphInput n, IntegerInput B (b^b) →
      1-δ/N ≤ (A.core.successProbability B (5/(b:ℝ))).toReal) →
    1-δ ≤ ((machine b (by have := le_max_left 20 ⌈11/ε⌉₊; omega) A).successProbability G ε).toReal := by
  let b := max 20 ⌈11/ε⌉₊
  let N := b*(b+Nat.log b n+1)
  have hb : 20 ≤ b := le_max_left _ _
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0<b by omega)
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.mul_pos (show 0<b by omega) (Nat.succ_pos _)
  have beR : 11/ε ≤ (b:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 20 ⌈11/ε⌉₊)
  have loss : 11/(b:ℝ) ≤ ε := (div_le_iff₀ hb0).mpr (by simpa only [mul_comm] using (div_le_iff₀ he).mp beR)
  dsimp only
  intro A fixed
  have H := arbitrary_weight_all_vertices A G hb (δ/N) (div_nonneg hd hN.le) fixed
  have eq : (N:ℝ)*(δ/N)=δ := by field_simp
  change 1-(N:ℝ)*(δ/N) ≤ _ at H
  rw [eq] at H
  exact H.trans (success_monotone _ G _ _ loss)

/-- The complete fixed-horizon reduction with the polynomial-time local
decoder used on the small full-input buffer. The radius L is chosen before
the number of vertices, input weights, or confidence parameter. -/
theorem polynomial_buffer_on_subgraphs (b : ℕ) (hb : 20≤b) :
    ∃ L : ℕ, ∀ {n} (G : GraphInput n) (δ₀ δ₁ : ℝ) (_ : 0≤δ₀) (_ : 0<δ₁)
      (A : ℕ → Labeled n),
      (∀ B : GraphInput n, B.edges⊆G.edges → IntegerInput B (b^b) →
        1-δ₀ ≤ ((A B.edges.card).core.successProbability B (1-(1-1/(b:ℝ))^2)).toReal) →
      let η := 1/(b:ℝ)
      let W := ((b^b:ℕ):ℝ)
      let factor := 1+η/W
      let hf : 1<factor := by
        have _h : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
        dsimp only [factor,η,W]; apply lt_add_of_pos_right; push_cast; positivity
      let adjusted := polyUnknown A factor hf (quota n η W δ₁) L (b^b)
      1-(b*(b+Nat.log b n+1):ℕ)*(δ₀+δ₁) ≤
        ((machine b (by omega) adjusted).successProbability G (11/(b:ℝ))).toReal := by
  have pos : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  obtain ⟨L,decode⟩ := buffer_correct (5/(b:ℝ)) (by positivity) (b^b) (by positivity)
  refine ⟨L,?_⟩
  intro n G δ₀ δ₁ h₀ h₁ A fixed
  let η := 1/(b:ℝ)
  let W := ((b^b:ℕ):ℝ)
  let factor := 1+η/W
  have hbR : 20 ≤ (b:ℝ) := by exact_mod_cast hb
  have hW : 1 ≤ W := by dsimp only [W]; exact_mod_cast Nat.one_le_pow _ _ (by omega : 0<b)
  have he : 0<η := div_pos (by norm_num) pos
  have small : η≤1 := (div_le_iff₀ pos).mpr (by linarith)
  have hf : 1<factor := by dsimp [factor]; exact lt_add_of_pos_right _ (div_pos he (by linarith))
  apply arbitrary_weight_subgraphs _ G hb _ (add_nonneg h₀ h₁.le)
  intro B hBG bound
  apply le_trans _ (poly_success A B factor hf (quota n η W δ₁) L (b^b) (5/(b:ℝ)) (fun q hq => decode B q hq bound))
  rw [labeledUnknown_core]
  have hi (e) (he : e ∈ B.edges) : 1 ≤ B.w e := by
    obtain ⟨k,eq,unit,_⟩ := bound e he; rw [eq]; exact_mod_cast unit
  have cap (e) (he : e ∈ B.edges) : (B.w e:ℝ) ≤ W := by
    obtain ⟨k,eq,_,le⟩ := bound e he; rw [eq]; dsimp only [W]; exact_mod_cast le
  have done := UnknownLength.one_pass_success B η W δ₀ δ₁ he small hW h₀ h₁ hi cap (fun N => (A N).core)
    (fun B' hsub hw => fixed B' (fun e he=>hBG (by
      let v : Record n:=⟨e,B'.w e,B'.positive e he⟩
      exact ((B.mem_records v).mp (hsub ((B'.mem_records v).mpr ⟨he,rfl⟩))).1)) (sub_integer B B' hsub hw (b^b) bound))
  rw [show 5/(b:ℝ)=5*η by dsimp [η];ring,show 1-(δ₀+δ₁)=1-δ₀-δ₁ by ring]
  exact done

theorem polynomial_buffer_from_fixed (b : ℕ) (hb : 20≤b) :
    ∃ L : ℕ, ∀ {n} (G : GraphInput n) (δ₀ δ₁ : ℝ) (_ : 0≤δ₀) (_ : 0<δ₁)
      (A : ℕ → Labeled n),
      (∀ B : GraphInput n, IntegerInput B (b^b) →
        1-δ₀ ≤ ((A B.edges.card).core.successProbability B (1-(1-1/(b:ℝ))^2)).toReal) →
      let η := 1/(b:ℝ)
      let W := ((b^b:ℕ):ℝ)
      let factor := 1+η/W
      let hf : 1<factor := by
        have _h : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
        dsimp only [factor,η,W]; apply lt_add_of_pos_right; push_cast; positivity
      let adjusted := polyUnknown A factor hf (quota n η W δ₁) L (b^b)
      1-(b*(b+Nat.log b n+1):ℕ)*(δ₀+δ₁) ≤
        ((machine b (by omega) adjusted).successProbability G (11/(b:ℝ))).toReal := by
  obtain ⟨L,uses⟩:=polynomial_buffer_on_subgraphs b hb
  refine ⟨L,?_⟩
  intro n G δ₀ δ₁ h₀ h₁ A fixed
  exact uses G δ₀ δ₁ h₀ h₁ A (fun B _=>fixed B)

end MatchingPTAS.WeightBlocks
