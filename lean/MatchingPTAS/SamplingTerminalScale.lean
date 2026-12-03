import MatchingPTAS.SamplingConcreteScales

/-! # Choosing a terminal cutoff after every concentration parameter

The required cutoff depends on the accuracy and the fixed estimator. It does
not depend on the graph, its rank, or the number of stages.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration

theorem exists_final_base (A H floor κ α x : ℝ) (hA : 0≤A) (hH : 0≤H)
    (hk : 0<κ) (hα : 0<α) (hx : 0≤x) (hx' : x<1) :
    ∃ B₀ : ℕ, floor≤B₀ ∧ 1≤B₀ ∧ ∀ B : ℝ, (B₀:ℝ)≤B →
      8/(B*(1-x))≤κ ∧ 2/(B*(1-x))≤α ∧ A/(B*(1-x))≤1 ∧
      ∀ r : ℝ, 0≤r → r/(B*(1-x))≤κ*r/2 ∧
      (r/B)*(H*((1+3+2*A)/(1-x)+2*A*x/(1-x)^2)+A/(1-x))≤κ*r/2 := by
  let gap := 1-x
  have hg : 0<gap := by dsimp [gap]; linarith
  let c := H*((1+3+2*A)/gap+2*A*x/gap^2)+A/gap
  have nc : 0≤c := by dsimp [c]; positivity
  let E := 8/gap+2/gap+A/gap+2*c
  let g := min κ (min α 1)
  have pg : 0<g := lt_min hk (lt_min hα zero_lt_one)
  obtain ⟨B₀,fl,one,all⟩ := terminal_cutoff pg floor E
  refine ⟨B₀,fl,one,?_⟩
  intro B big
  have bp : 0<B := zero_lt_one.trans_le ((show (1:ℝ)≤B₀ by exact_mod_cast one).trans big)
  have kr : g≤κ := min_le_left _ _
  have ar : g≤α := (min_le_right _ _).trans (min_le_left _ _)
  have unit : g≤1 := (min_le_right _ _).trans (min_le_right _ _)
  have e := (div_le_iff₀ bp).mp (all B big)
  have two : 0≤2/gap := by positivity
  have rate : 0≤A/gap := by positivity
  have eight : 0≤8/gap := by positivity
  have e8 : 8/gap≤κ*B := by dsimp [E] at e; linarith only [e,two,rate,nc,mul_le_mul_of_nonneg_right kr bp.le]
  have e2 : 2/gap≤α*B := by dsimp [E] at e; linarith only [e,eight,rate,nc,mul_le_mul_of_nonneg_right ar bp.le]
  have e2k : 2/gap≤κ*B := by dsimp [E] at e; linarith only [e,eight,rate,nc,mul_le_mul_of_nonneg_right kr bp.le]
  have eA : A/gap≤1*B := by dsimp [E] at e; linarith only [e,eight,two,nc,mul_le_mul_of_nonneg_right unit bp.le]
  have ec : 2*c≤κ*B := by dsimp [E] at e; linarith only [e,eight,two,rate,mul_le_mul_of_nonneg_right kr bp.le]
  have f (u v : ℝ) (h : u/gap≤v*B) : u/(B*(1-x))≤v := by
    apply (div_le_iff₀ (mul_pos bp hg)).mpr
    change u≤v*(B*gap)
    simpa only [mul_assoc] using (div_le_iff₀ hg).mp h
  refine ⟨f 8 κ e8,f 2 α e2,f A 1 eA,?_⟩
  intro r hr
  have small := f 2 κ e2k
  have cost := (div_le_iff₀ bp).mpr ec
  constructor
  · calc _ = (2/(B*(1-x)))*(r/2) := by field_simp
         _ ≤ κ*(r/2) := mul_le_mul_of_nonneg_right small (by positivity)
         _ = _ := by ring
  · change (r/B)*c ≤ κ*r/2
    calc _ = (2*c/B)*(r/2) := by ring
         _ ≤ κ*(r/2) := mul_le_mul_of_nonneg_right cost (by positivity)
         _ = _ := by ring

end MatchingPTAS.Acquisition
