import MatchingPTAS.SamplingTrainingEvents
import MatchingPTAS.SamplingTrainingFacts
import MatchingPTAS.SamplingAcquisition

/-! # From physical training events to joint rank and size certificates

The same physical graph is used in the score and low-degree events. Score
failures are charged by their first occurrence. The number of low-degree
departures has a separate, unweighted charge.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration
variable {n m : ℕ}

structure Measurements (n m : ℕ) where
  H : Finset (Edge n)
  code : Edge n ↪ Fin m
  z : ℕ → Fin m → Option Bool
  accuracy : ℕ → ℚ
  halfScale : ℕ → ℕ
  exponent : ℕ
  rank : ℝ
  eventCost : ℕ → ℝ

def measureBad (x : Measurements n m) (cfg : Config n) (N : ℕ) (d : Input n) (R : ℕ → Finset (Edge n)) (i : ℕ) :=
  scoreFailureSet x.H (stage cfg N d R i) cfg i x.code (x.z i) (x.accuracy i)

def measureTol (x : Measurements n m) (cfg : Config n) (i : ℕ) : ℝ := (cfg.size i : ℝ)*x.accuracy i

def measureTail (x : Measurements n m) (i : ℕ) := x.rank/(x.halfScale i : ℝ)^x.exponent

def scoreWeight (a : RankBudget n) (v : Fin n) := 1+|a.score v-eligible a.C v|

def physicalLedgerBound (x : Measurements n m) (cfg : Config n) (N : ℕ) (D : ℕ → ℝ) (θ : ℝ) :=
  let a i := (cfg.size i : ℝ)
  let t := prefixLoad (measureTol x cfg) N
  (∑ i ∈ range N, x.eventCost i*(1+2*(1+t+θ*(2+t))+tailAllowance a D N i))+
    ∑ i ∈ range N,a i*measureTail x i

/-- The bounded observations, the exact correspondence of observed edge lists,
and the degree invariant at the start of every physical stage. -/
structure PhysicalHistory (cfg : Config n) (N : ℕ) (d : Input n) (R : ℕ → Finset (Edge n))
    (a : RankBudget n) (s : SpaceBudget n) (x : Measurements n m) : Prop where
  decreasing : Antitone R
  nonnegative : ∀ i, 0 ≤ cfg.size i
  accuracyNonneg : ∀ i, 0 ≤ x.accuracy i
  scoreEquals : a.score = fun v => (cfg.score v x.H : ℝ)
  nonnegativeScore : ∀ v, 0 ≤ a.score v
  dominates : ∀ v, eligible a.C v ≤ 2*a.score v
  exceptions : a.E = failures (measureBad x cfg N d R) N
  simple : ∀ i, (d.training i).second.Nodup
  reference : ∀ i < N, (d.training i).reference=stageReference x.H x.code (x.z i)
  candidate : ∀ i < N, internalEdges (d.training i).second.toFinset (active (run cfg d.training i) i)=
    stageCandidate (stage cfg N d R i) x.code (x.z i)
  bounded : ∀ i < N, eventWeight (scoreWeight a) (observedError x.H (stage cfg N d R i) x.code cfg.radius cfg.support cfg.score
    (cfg.referenceRate i) (cfg.candidateRate i) (x.accuracy i)) (x.z i) ≤ x.eventCost i
  scaleNonneg : ∀ i, 0 ≤ s.scale i
  positiveInteger : ∀ i ≤ N, 0 < x.halfScale i
  aboveHalf : ∀ i ≤ N, ((x.halfScale i/2:ℕ):ℝ) ≤ s.scale i
  heavy : ∀ i ≤ N, GraphBudget (stage cfg N d R i) (scoreWeight a) (x.halfScale i) x.exponent x.rank

/-- The cumulative error, the ordinary load and the actual returned-edge
space certificate all follow from observable bounds on individual stages. -/
theorem complete_score_ledger (cfg : Config n) (N : ℕ) (d : Input n) (R : ℕ → Finset (Edge n))
    (a : RankBudget n) (s : SpaceBudget n) (x : Measurements n m) (p : PhysicalHistory cfg N d R a s x)
    (cover : ∀ i < N, ∀ e ∈ stage cfg N d R i, e.lo ∈ s.Z ∨ e.hi ∈ s.Z)
    (sufCover : ∀ e ∈ d.suffix.toFinset, e.lo ∈ s.Z ∨ e.hi ∈ s.Z)
    (mask : a.C ⊆ a.F) (matching : IsMatching a.comparison) (adm : ∀ e ∈ a.comparison,e.lo ∈ a.F ∧ e.hi ∈ a.F)
    (θ l1 ledger α t : ℝ) (hθ : 0 ≤ θ) (hα : 0 ≤ α)
    (schedule : ∀ i,(cfg.size i:ℝ)=(cfg.size 0:ℝ)+θ*prefixLoad (fun j => (cfg.size j:ℝ)) i)
    (first : (cfg.size 0:ℝ)*(∑ v,a.score v) ≤ θ)
    (scoreMass : ∑ v, |a.score v-eligible a.C v| ≤ l1)
    (fitLedger : physicalLedgerBound x cfg N s.scale θ ≤ ledger)
    (small : a.cap ≤ 3/2) (cap : 1+prefixLoad (measureTol x cfg) N+θ*(2+prefixLoad (measureTol x cfg) N) ≤ (a.cap:ℝ))
    (tolerance : prefixLoad (measureTol x cfg) N ≤ (a.tolerance:ℝ))
    (fitScore : 2*(a.cap:ℝ)*l1+ledger ≤ (a.scoreError:ℝ)) (fitExc : ledger ≤ (a.exceptionLoad:ℝ))
    (prefixCounts : ∀ i < N, ((internalEdges (stage cfg N d R i) a.C \ d.suffix.toFinset).card:ℝ) ≤
      4*α*(internalEdges (stage cfg N d R i) a.C).card+t)
    (fitMissing : 8*α*((s.Z ∩ a.C).card*(2*(a.cap:ℝ))+ledger)+2*t*(∑ i ∈ range N, (cfg.size i:ℝ)) ≤ (a.missingLoad:ℝ))
    (spacePositive : ∀ i ≤ N, 0 < s.scale i) (spaceRate : 0 ≤ s.rateCap)
    (rates : ∀ j ≤ N, ∑ i ∈ (range N).filter (fun i => i ≤ j), (cfg.size i:ℝ) ≤ s.rateCap/s.scale j)
    (spaceTail : ∀ i ≤ N, measureTail x i ≤ s.tail i) (ordinary : 2*(a.cap:ℝ) ≤ s.ordinaryCap) (exc : ledger ≤ s.exceptional) :
    GoodRank cfg N d R a ∧ GoodSpace cfg N d R a s ∧ (a.E.card:ℝ) ≤ ledger ∧
    (∀ v ∉ a.E, cumulative cfg N d R (eligible a.C) v ≤ 2*(a.cap:ℝ)) ∧
    ∑ v ∈ a.E, cumulative cfg N d R (eligible a.C) v ≤ ledger := by
  classical
  let G := stage cfg N d R
  let w i := (cfg.size i:ℝ)
  let tol := measureTol x cfg
  let bad := measureBad x cfg N d R
  have nn (i : ℕ) : 0 ≤ w i := by dsimp [w]; exact_mod_cast p.nonnegative i
  have nt (i : ℕ) : 0 ≤ tol i := mul_nonneg (nn i) (by exact_mod_cast p.accuracyNonneg i)
  have one (v : Fin n) : 1 ≤ scoreWeight a v := by unfold scoreWeight; linarith [abs_nonneg (a.score v-eligible a.C v)]
  have nw (v : Fin n) : 0 ≤ scoreWeight a v := zero_le_one.trans (one v)
  have inc (v : Fin n) (i : ℕ) (_ : i<N) : w i*neighborLoad (G i) a.score v ≤ θ*(1+load i G w a.score v) :=
    driver_increment_bound cfg d.training N R p.decreasing a.score p.nonnegativeScore w nn θ hθ schedule first v i
  have actual (v : Fin n) (i : ℕ) (hi : i<N) (hv : v ∉ bad i) :
      |w i*neighborLoad (G i) a.score v-observedIncrement cfg d.training v i| ≤ tol i := by
    have z := scoreFailureAccurate x.H (G i) cfg d.training i x.code (x.z i) (x.accuracy i) v hv
      (p.simple i) (p.reference i hi) (p.candidate i hi) (p.nonnegative i)
    change |(cfg.size i:ℝ)*neighborLoad (G i) a.score v-observedIncrement cfg d.training v i| ≤ (cfg.size i:ℝ)*x.accuracy i
    rw [p.scoreEquals]; exact z
  have cost (i : ℕ) (hi : i<N) : ∑ v ∈ bad i,scoreWeight a v ≤ x.eventCost i :=
    (scoreFailureWeight x.H (G i) cfg i x.code (x.z i) (x.accuracy i) (scoreWeight a)).le.trans (p.bounded i hi)
  have heavy (i : ℕ) (hi : i≤N) :
      ∑ v, scoreWeight a v*(if s.scale i < neighborLoad (G i) (fun _ => 1) v then neighborLoad (G i) (fun _ => 1) v else 0) ≤ measureTail x i :=
    graph_budget_overscale (G i) (scoreWeight a) (x.halfScale i) x.exponent x.rank (s.scale i)
      (p.heavy i hi) nw (p.positiveInteger i hi) (p.aboveHalf i hi)
  have paid := driver_failure_ledger cfg d.training N R w nn a.score a.C p.dominates bad (scoreWeight a) nw θ hθ tol s.scale
    x.eventCost (measureTail x) nt p.scaleNonneg inc actual cost (fun i hi => heavy i hi.le)
  have paid' : ∑ v ∈ a.E,(1+|a.score v-eligible a.C v|)*(1+cumulative cfg N d R (eligible a.C) v) ≤ ledger := by
    rw [p.exceptions]; exact paid.trans fitLedger
  have regular (v : Fin n) (hv : v ∉ a.E) (i : ℕ) (hi : i<N) :=
    actual v i hi (fun he => hv (p.exceptions ▸ mem_biUnion.mpr ⟨i,mem_range.mpr hi,he⟩))
  obtain ⟨rankGood,reg,cardBad,excBad⟩ := good_rank_from_stages cfg N d R a s.Z cover p.nonnegative p.simple mask matching adm
    p.dominates θ hθ tol nt small cap tolerance inc regular l1 ledger scoreMass paid' fitScore fitExc α t hα prefixCounts fitMissing
  refine ⟨rankGood,⟨sufCover,spacePositive,spaceRate,?_,rates,?_,fun v hv => (reg v hv).trans ordinary,excBad.trans exc⟩,cardBad,reg,excBad⟩
  · have hcap : (0:ℝ) ≤ a.cap := by exact_mod_cast rankGood.capNonneg
    linarith
  · intro i hi
    have wh := (heavy i hi).trans (spaceTail i hi)
    simp_rw [true_degree_count] at wh
    apply le_trans _ wh
    apply Finset.sum_le_sum; intro v _
    let dv := ((LocalPatterns.incident (G i) v).card:ℝ)
    let k := if s.scale i < dv then dv else 0
    have hk : 0 ≤ k := by unfold k; split; exact Nat.cast_nonneg _; exact le_rfl
    change k ≤ scoreWeight a v*k
    simpa using mul_le_mul_of_nonneg_right (one v) hk

end MatchingPTAS.Acquisition
