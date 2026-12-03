import MatchingPTAS.SamplingFrozen
import MatchingPTAS.SamplingFinalSpace
import MatchingPTAS.SamplingAcquisitionSets
import MatchingPTAS.SamplingOnlineArchive

/-! # A single finite acquisition call on original input edges

The algorithm uses the sampled training intervals and its public final departure
indices. The analysis supplies the latent eligible set, the benchmark matching,
and the numerical error bounds for a realized training history.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Sampling
variable {n k : ℕ}

structure Input (n : ℕ) where
  training : ℕ → Batch n
  suffix : List (Edge n)

def rule (cfg : Config n) (N : ℕ) (d : Input n) :=
  departureHash N (SamplingDriver.exit cfg d.training N) cfg.size d.suffix.toFinset

def returned (L : ℕ) (d : Input n) (z : Edge n → Bool) : Finset (Edge n) := archiveFromStream L z d.suffix

theorem original_and_bounded (L : ℕ) (d : Input n) (z : Edge n → Bool) :
    returned L d z ⊆ d.suffix.toFinset ∧ (returned L d z).card ≤ L := archive_physical_and_bounded _ _ _

def stage (cfg : Config n) (N : ℕ) (d : Input n) (remaining : ℕ → Finset (Edge n)) :=
  stageGraph remaining (SamplingDriver.exit cfg d.training N)

theorem stage_causal (cfg : Config n) (N : ℕ) (d : Input n) (R : ℕ → Finset (Edge n)) (i : ℕ) (hi : i ≤ N) :
    stage cfg N d R i = internalEdges (R i) (active (run cfg d.training i) i) := by
  rw [active_at cfg d.training i N hi]; rfl

def cumulative (cfg : Config n) (N : ℕ) (d : Input n) (remaining : ℕ → Finset (Edge n)) (h : Fin n → ℝ) :=
  LoadTransfer.load N (stage cfg N d remaining) (fun i => (cfg.size i:ℝ)) h

def accumulatedMass (cfg : Config n) (N : ℕ) (d : Input n) (remaining : ℕ → Finset (Edge n)) :=
  edgeMass N (stage cfg N d remaining) (fun i => (cfg.size i:ℝ))

structure RankBudget (n : ℕ) where
  F : Finset (Fin n)
  C : Finset (Fin n)
  E : Finset (Fin n)
  score : Fin n → ℝ
  comparison : Finset (Edge n)
  cap : ℚ
  tolerance : ℚ
  scoreError : ℚ
  exceptionLoad : ℚ
  missingLoad : ℚ

/-- Quantities controlled by the estimation and prefix-loss theorems. There
is no archive distribution or conclusion about its matching in these premises. -/
structure GoodRank (cfg : Config n) (N : ℕ) (d : Input n) (R : ℕ → Finset (Edge n)) (a : RankBudget n) : Prop where
  eligibleSubset : a.C ⊆ a.F
  matching : IsMatching a.comparison
  admissible : ∀ e ∈ a.comparison, e.lo ∈ a.F ∧ e.hi ∈ a.F
  capNonneg : 0 ≤ a.cap
  capSmall : a.cap ≤ 3/2
  tolNonneg : 0 ≤ a.tolerance
  stopped : ∀ v ∈ a.C, v ∉ a.E → cumulative cfg N d R a.score v ≤ a.cap
  hit : ∀ v ∈ regularHits cfg d.training N a.C a.E, 1-(a.tolerance:ℝ) ≤ cumulative cfg N d R a.score v
  estimates : ∑ v ∈ a.C, |cumulative cfg N d R (eligible a.C) v-cumulative cfg N d R a.score v| ≤ (a.scoreError:ℝ)
  exceptional : ∑ v ∈ a.E, cumulative cfg N d R (eligible a.C) v ≤ (a.exceptionLoad:ℝ)
  missing : ∑ v ∈ a.C, (cumulative cfg N d R (eligible a.C) v -
    edgeLoad d.suffix.toFinset (accumulatedMass cfg N d R) (eligible a.C) v) ≤ (a.missingLoad:ℝ)

def rankCutoff (cfg : Config n) (N : ℕ) (d : Input n) (a : RankBudget n) (u : ℚ) : ℚ :=
  ((a.comparison.card:ℚ) - (a.comparison \ d.suffix.toFinset).card -
    (excluded cfg d.training N a.F a.C a.E).card - a.comparison.card*a.tolerance -
    a.scoreError-a.missingLoad-8*(a.scoreError+a.exceptionLoad))/33-u

theorem rule_valid (cfg : Config n) (N : ℕ) (d : Input n) (nonnegative : ∀ i, 0 ≤ cfg.size i)
    (e : Edge n) : 0 ≤ rule cfg N d e ∧ rule cfg N d e ≤ 1 := by
  have pos : 0 ≤ departureMass N (SamplingDriver.exit cfg d.training N) cfg.size e := Finset.sum_nonneg (fun i _ => nonnegative i)
  unfold rule departureHash; split_ifs <;> simp [pos]

/-- Rank failure for the actual final probabilities computed by the array
procedure, prior to the deterministic archive cap. -/
theorem rank_from_training (cfg : Config n) (N : ℕ) (d : Input n) (nonnegative : ∀ i, 0 ≤ cfg.size i)
    (R : ℕ → Finset (Edge n)) (unseen : ∀ i ≤ N, d.suffix.toFinset ⊆ R i)
    (a : RankBudget n) (good : GoodRank cfg N d R a)
    (owner : Edge n → Fin k) (cover : Fin k → Fin n) (covered : ∀ e ∈ d.suffix.toFinset, e.Incident (cover (owner e))) (hk : 0<k)
    (u : ℚ) (hu : 0 ≤ u) :
    ((mean (rule cfg N d) (fun z => if archiveRank (fun e => z e && decide (e ∈ internalEdges d.suffix.toFinset a.F)) ≤ rankCutoff cfg N d a u then 1 else 0):ℚ):ℝ) ≤
      Real.exp (-2*(u:ℝ)^2/k) := by
  let x := departureMass N (SamplingDriver.exit cfg d.training N) cfg.size
  have hx (e : Edge n) : 0 ≤ x e := Finset.sum_nonneg fun i _ => nonnegative i
  have w (e : Edge n) (he : e ∈ d.suffix.toFinset) : (x e:ℝ) = accumulatedMass cfg N d R e := by
    unfold accumulatedMass stage
    rw [suffix_rate_lookup N R _ _ _ (fun i hi => unseen i hi.le) e he]; dsimp [x,departureMass]; push_cast; rfl
  have pr (e : Edge n) (he : e ∈ d.suffix.toFinset) : min 1 (x e) ≤ rule cfg N d e := by
    unfold rule departureHash; rw [if_pos he]; split <;> first | exact min_le_left _ _ | exact le_rfl
  have ct (e : Edge n) (he : e ∈ d.suffix.toFinset) (hl : e.lo ∈ activeVertices (SamplingDriver.exit cfg d.training N) N)
      (hr : e.hi ∈ activeVertices (SamplingDriver.exit cfg d.training N) N) : rule cfg N d e=1 := by
    simp only [rule,departureHash,if_pos he,if_pos (show e ∈ internalEdges d.suffix.toFinset (activeVertices (SamplingDriver.exit cfg d.training N) N) from mem_filter.mpr ⟨he,hl,hr⟩)]
  exact frozen_suffix_rank N (stage cfg N d R) (fun i => (cfg.size i:ℝ)) (fun i => by exact_mod_cast nonnegative i)
    d.suffix.toFinset a.comparison good.matching a.C a.F a.E (excluded cfg d.training N a.F a.C a.E)
    (activeVertices (SamplingDriver.exit cfg d.training N) N) (regularHits cfg d.training N a.C a.E)
    good.eligibleSubset ((fun e he => good.admissible e he)) ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
    (fun e he => stopping_dichotomy cfg d.training N a.F a.C a.E e (good.admissible e (mem_inter.mp he).1))
    x (rule cfg N d) hx w (rule_valid cfg N d nonnegative) (fun e he => by simp [rule,departureHash,he]) pr ct owner cover covered hk
    (cumulative cfg N d R a.score) a.cap a.tolerance a.scoreError a.exceptionLoad a.missingLoad u good.capNonneg good.capSmall good.tolNonneg hu
    good.stopped good.hit good.estimates good.exceptional good.missing

end MatchingPTAS.Acquisition
