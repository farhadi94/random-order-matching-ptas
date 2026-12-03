import MatchingPTAS.SamplingVisibleRule
import MatchingPTAS.SamplingAfterTraining

/-! # Conditional training and a single acquisition guarantee

The proof averages over the complete finite training history, then over one
fresh public hash for the remaining original labels. All histories and all
per-edge coins return a subgraph of the original suffix with bounded size.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Sampling Real
variable {n k : ℕ}

structure SpaceBudget (n : ℕ) where
  Z : Finset (Fin n)
  scale : ℕ → ℝ
  tail : ℕ → ℝ
  rateCap : ℝ
  ordinaryCap : ℝ
  exceptional : ℝ

structure GoodSpace (cfg : Config n) (N : ℕ) (d : Input n) (R : ℕ → Finset (Edge n)) (a : RankBudget n) (s : SpaceBudget n) : Prop where
  covers : ∀ e ∈ d.suffix.toFinset, e.lo ∈ s.Z ∨ e.hi ∈ s.Z
  positive : ∀ i ≤ N, 0 < s.scale i
  rateNonnegative : 0 ≤ s.rateCap
  capNonnegative : 0 ≤ s.ordinaryCap
  rates : ∀ j ≤ N, ∑ i ∈ (range N).filter (fun i => i ≤ j), (cfg.size i:ℝ) ≤ s.rateCap/s.scale j
  overscale : ∀ i ≤ N, ∑ v, (if s.scale i < (LocalPatterns.incident (stage cfg N d R i) v).card then ((LocalPatterns.incident (stage cfg N d R i) v).card : ℝ) else 0) ≤ s.tail i
  regular : ∀ v ∉ a.E, cumulative cfg N d R (eligible a.C) v ≤ s.ordinaryCap
  exceptionalLoad : ∑ v ∈ a.E, cumulative cfg N d R (eligible a.C) v ≤ s.exceptional

def intensityBudget (N : ℕ) (a : RankBudget n) (s : SpaceBudget n) : ℝ :=
  ((s.Z ∩ a.C).card+a.Cᶜ.card)*s.ordinaryCap+2*s.exceptional+
  (a.Cᶜ.card*s.rateCap+∑ i ∈ range (N+1), (s.rateCap/s.scale i)*s.tail i)+s.Z.card*s.scale N+s.tail N

/-- Rank and space refer to one literal run of the bounded original-edge
archive, not to independent copies of its acceptance coins. -/
theorem one_call (cfg : Config n) (N : ℕ) (d : Input n) (nonnegative : ∀ i, 0 ≤ cfg.size i)
    (R : ℕ → Finset (Edge n)) (unseen : ∀ i ≤ N, d.suffix.toFinset ⊆ R i)
    (a : RankBudget n) (rank : GoodRank cfg N d R a) (s : SpaceBudget n) (space : GoodSpace cfg N d R a s)
    (owner : Edge n → Fin k) (cover : Fin k → Fin n) (covered : ∀ e ∈ d.suffix.toFinset, e.Incident (cover (owner e))) (hk : 0<k)
    (u : ℚ) (hu : 0 ≤ u) (hard K : ℕ) (fits : K ≤ hard) (cut : ℚ) (accuracy : cut ≤ rankCutoff cfg N d a u) :
    ((mean (rule cfg N d) (fun z => if optimumWeight (internalEdges (returned hard d z) a.F) (fun _ => 1) ≤ cut ∨ K ≤ (rawSelected d z).card ∨ K ≤ (returned hard d z).card then 1 else 0):ℚ):ℝ) ≤
      exp (-2*(u:ℝ)^2/k) + exp (intensityBudget N a s-K*Real.log 2) := by
  have hRank := rank_from_training cfg N d nonnegative R unseen a rank owner cover covered hk u hu
  have hSpace := public_suffix_space N R (SamplingDriver.exit cfg d.training N) (exit_le cfg d.training N)
    cfg.size nonnegative d.suffix.toFinset unseen a.C s.Z a.E space.covers s.scale space.positive s.rateCap s.ordinaryCap s.exceptional
    space.rateNonnegative space.capNonnegative space.rates s.tail space.overscale space.regular space.exceptionalLoad K
  apply returned_raw_failure d.suffix a.F hard K fits (rule cfg N d) (rule_valid cfg N d nonnegative) cut _ _ _ hSpace
  apply le_trans _ hRank; apply Rat.cast_le.mpr
  apply mean_mono (rule cfg N d) (rule_valid cfg N d nonnegative)
  intro z; split_ifs <;> grind

/-- A transparent numerical condition on the estimation losses suffices to
get the claimed 1/33 multiple of the comparison size, with additive loss. -/
theorem cutoff_from_errors (cfg : Config n) (N : ℕ) (d : Input n) (a : RankBudget n) (u tol : ℚ)
    (h : (a.comparison \ d.suffix.toFinset).card + ((a.F \ a.C).card:ℚ) + a.E.card +
      (degreeDepartures cfg d.training N a.C).card + a.comparison.card*a.tolerance +
      9*a.scoreError+a.missingLoad+8*a.exceptionLoad+33*u ≤ 33*tol) :
    (a.comparison.card:ℚ)/33 - tol ≤ rankCutoff cfg N d a u := by
  have ex : ((excluded cfg d.training N a.F a.C a.E).card:ℚ) ≤ (a.F \ a.C).card+a.E.card+(degreeDepartures cfg d.training N a.C).card := by
    exact_mod_cast excluded_size cfg d.training N a.F a.C a.E
  unfold rankCutoff; linarith

/-- Actual optimal cardinality of the original eligible comparison graph. -/
def benchmark (J : Finset (Edge n)) (F : Finset (Fin n)) : ℕ := (optimumMatching (internalEdges J F) (fun _ => 1)).card

theorem physical_benchmark (J : Finset (Edge n)) (F : Finset (Fin n)) :
    let P := optimumMatching (internalEdges J F) (fun _ => 1)
    IsMatching P ∧ P ⊆ J ∧ (∀ e ∈ P, e.lo ∈ F ∧ e.hi ∈ F) ∧ P.card=benchmark J F := by
  let P := optimumMatching (internalEdges J F) (fun _ => 1)
  have hp := (optimumMatching_spec (internalEdges J F) (fun _ => 1)).1
  exact ⟨hp.2,fun _ he => (mem_filter.mp (hp.1 he)).1,fun _ he => (mem_filter.mp (hp.1 he)).2,rfl⟩

/-- A finite acquiring algorithm with a hard cap and a 1/33 comparison
guarantee. The only probabilistic hypothesis about training is the fraction
of complete histories violating the stated numerical stage budgets. -/
theorem physical_acquisition {Ω : Type*} [DecidableEq Ω]
    (worlds bad : Finset Ω) (nonempty : worlds.Nonempty)
    (cfg : Ω → Config n) (N cap small : ℕ) (fits : small ≤ cap) (d : Ω → Input n) (nonnegative : ∀ ω i, 0 ≤ (cfg ω).size i)
    (J : Ω → Finset (Edge n)) (a : Ω → RankBudget n) (R : Ω → ℕ → Finset (Edge n))
    (s : Ω → SpaceBudget n) (k : ℕ) (hk : 0<k) (owner : Ω → Edge n → Fin k) (cover : Ω → Fin k → Fin n)
    (u loss : ℚ) (hu : 0 ≤ u) (ξ budget : ℝ)
    (badTraining : (bad.card:ℝ) ≤ ξ*worlds.card)
    (good : ∀ ω ∈ worlds, ω ∉ bad →
      (∀ i ≤ N, (d ω).suffix.toFinset ⊆ R ω i) ∧ GoodRank (cfg ω) N (d ω) (R ω) (a ω) ∧ GoodSpace (cfg ω) N (d ω) (R ω) (a ω) (s ω) ∧
      (∀ e ∈ (d ω).suffix.toFinset, e.Incident (cover ω (owner ω e))) ∧ ((a ω).comparison.card = benchmark (J ω) (a ω).F) ∧
      ((a ω).comparison.card:ℚ)/33 - loss ≤ rankCutoff (cfg ω) N (d ω) (a ω) u ∧ intensityBudget N (a ω) (s ω) ≤ budget) :
    (∀ ω z, returned cap (d ω) z ⊆ (d ω).suffix.toFinset ∧ (returned cap (d ω) z).card ≤ cap) ∧
    (∑ ω ∈ worlds, ((mean (arrivalBias (cfg ω) N (d ω).training) (fun z =>
       if optimumWeight (internalEdges (returned cap (d ω) z) (a ω).F) (fun _ => 1) ≤ (benchmark (J ω) (a ω).F:ℚ)/33-loss ∨ small ≤ (rawSelected (d ω) z).card ∨ small ≤ (returned cap (d ω) z).card then 1 else 0):ℚ):ℝ)) / worlds.card ≤
       ξ + exp (-2*(u:ℝ)^2/k) + exp (budget-small*Real.log 2) := by
  refine ⟨fun ω z => original_and_bounded _ _ _,?_⟩
  have eq (ω : Ω) := visible_pair_law (cfg ω) N (d ω) cap (fun original raw => if optimumWeight (internalEdges original (a ω).F) (fun _ => 1) ≤ (benchmark (J ω) (a ω).F:ℚ)/33-loss ∨ small ≤ raw.card ∨ small ≤ original.card then 1 else 0)
  simp_rw [eq]
  let q := exp (-2*(u:ℝ)^2/k) + exp (budget-small*Real.log 2)
  let fail (ω : Ω) := ((mean (rule (cfg ω) N (d ω)) (fun z => if optimumWeight (internalEdges (returned cap (d ω) z) (a ω).F) (fun _ => 1) ≤ (benchmark (J ω) (a ω).F:ℚ)/33-loss ∨ small ≤ (rawSelected (d ω) z).card ∨ small ≤ (returned cap (d ω) z).card then 1 else 0):ℚ):ℝ)
  have nn : 0 ≤ q := by dsimp [q]; positivity
  have per (ω : Ω) (hw : ω ∈ worlds) : fail ω ≤ (if ω ∈ bad then 1 else 0) + q := by
    by_cases hb : ω ∈ bad
    · rw [if_pos hb]
      have h := mean_mono (rule (cfg ω) N (d ω)) (rule_valid (cfg ω) N (d ω) (nonnegative ω)) (fun z =>
        (show (if optimumWeight (internalEdges (returned cap (d ω) z) (a ω).F) (fun _ => 1) ≤ (benchmark (J ω) (a ω).F:ℚ)/33-loss ∨ small ≤ (rawSelected (d ω) z).card ∨ small ≤ (returned cap (d ω) z).card then (1:ℚ) else 0) ≤ 1 by split <;> norm_num))
      rw [mean_const] at h
      have hh : fail ω ≤ 1 := by dsimp [fail]; exact_mod_cast h
      linarith
    · rw [if_neg hb,zero_add]; obtain ⟨unseen,hr,hs,hc,hcomp,he,hbgt⟩ := good ω hw hb
      rw [hcomp] at he
      apply (one_call (cfg ω) N (d ω) (nonnegative ω) (R ω) unseen (a ω) hr (s ω) hs (owner ω) (cover ω) hc hk u hu cap small fits _ he).trans
      exact add_le_add_right (Real.exp_le_exp.mpr (sub_le_sub_right hbgt _)) _
  have total := Finset.sum_le_sum (s := worlds) per
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at total
  have badCount : ((worlds.filter (fun ω => ω ∈ bad)).card:ℝ) ≤ bad.card := by
    exact_mod_cast (Finset.card_le_card (show worlds.filter (fun ω => ω ∈ bad) ⊆ bad from fun _ h => (mem_filter.mp h).2))
  have pos : (0:ℝ) < worlds.card := by exact_mod_cast nonempty.card_pos
  apply (div_le_iff₀ pos).mpr; change (∑ ω ∈ worlds, fail ω) ≤ _
  dsimp [q] at total; nlinarith

end MatchingPTAS.Acquisition
