import MatchingPTAS.SamplingTapeRows
import MatchingPTAS.SamplingSuccessfulTape
import MatchingPTAS.AdaptiveTraining

/-! # The formal training test supplies the acquisition history

The first and second physical samples identify the very same score faults as
the test on stored array increments. The third sample supplies the next
degree invariant and a separate unweighted count of incorrect departures.
-/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration LocalPatterns EndpointSample
variable {n m : ℕ}

def tapeMeasurements (par : ScoreParameters) (H : Finset (Edge n)) (code : Edge n ↪ Fin m)
    (pair : ℕ → Fin m → Option Bool) (N : ℕ → ℕ) (A : ℚ) (j : ℕ) (r : ℝ) : Measurements n m :=
  ⟨H,code,pair,fun i => (N i:ℚ)/(A*dyadicCutoff par.exponent (N i)),N,2*j,r,fun i => par.outlierBound*r/(N i:ℝ)^j⟩

def tapeData (X : TrainingTest n m) (S : ℕ) (t : X.Tape S 0) (xs : List (Edge n)) : TraceInput n m :=
  ⟨X.cfg,X.reference,xs,X.code,fun i => (X.marks S 0 t i).1,fun i => (X.marks S 0 t i).2⟩

/-- On this actual successful tape, all score/degree event premises in both
the complete training ledger and the third-window payment hold. -/
theorem tape_history (par : ScoreParameters) (R d j S : ℕ) (r : ℝ) (A : ℚ) (H G : Finset (Edge n))
    (rule : Fin n → Finset (Edge n) → ℚ) (code : Edge n ↪ Fin m)
    (N : ℕ → ℕ) (size D : ℕ → ℚ) (a : RankBudget n) (s : SpaceBudget n)
    (hA : 0<A) (pos : ∀ i,0<size i) (validN : ∀ i≤S,0<N i)
    (positive : ∀ i,0≤s.scale i) (cut : ∀ i≤S,((N i/2:ℕ):ℝ)≤s.scale i)
    (scoreEq : a.score=fun w => score par.polynomial R d H w (rule w))
    (coreEq : a.C=eligibleCore par.polynomial R d H rule)
    (xs : List (Edge n)) (simple : xs.Nodup) :
    let X := scoreTest par R d j r A H G rule code N size D
    ∀ t : X.Tape S 0,
    let y := tapeData X S t xs
    let x := tapeMeasurements par H code y.pair N A j r
    let inp := y.input S
    a.E=failures (measureBad x y.cfg S inp y.R) S →
    X.Admissible 0 ⟨initial n,xs⟩ → ¬X.deviates S 0 ⟨initial n,xs⟩ t →
    PhysicalHistory y.cfg S inp y.R a s x ∧
    (∀ i<S, ((lowRemovalSet (y.postGraph i) (thirdGraph y.cfg y.batch i) (D i) (y.cfg.degreeLimit i)).card:ℝ) ≤ r/(N i:ℝ)^(2*j)) := by
  intro X t y x inp exceptional start pass
  have all := X.observed_trace S t xs pass start
  have status (i : ℕ) (hi : i≤S) : X.Admissible i (y.cur i) := all.1 i hi
  have test (i : ℕ) (hi : i<S) : ¬X.sampleFault i (y.cur i) (y.pair i) ∧
      ¬X.thirdFault i (y.cur i) (y.pair i) (y.third i) := all.2 i hi
  have weight : scoreWeight a=X.weight := by funext v; rw [scoreWeight,scoreEq,coreEq]; rfl
  have config : a.score=fun v => (y.cfg.score v x.H:ℝ) := by
    rw [scoreEq]; funext w
    change (((rawScore _ _ _ _:ℚ):ℝ)^2) = ((rawScore _ _ _ _ ^2:ℚ):ℝ)
    push_cast <;> rfl
  have pp (v : Fin n) : 0≤a.score v := by rw [scoreEq]; exact sq_nonneg _
  have dom (v : Fin n) : eligible a.C v≤2*a.score v := by
    rw [coreEq,scoreEq]
    exact Eligibility.indicator_le_score _ _ (fun w => sq_nonneg _) _
  refine ⟨⟨y.shrinking,fun i=>(pos i).le,?_,config,pp,dom,exceptional,fun i=>y.simple_second simple i,
    fun _ _=>rfl,fun i hi=>y.candidate S i hi.le,?_,positive,validN,cut,?_⟩,?_⟩
  · intro i
    change 0≤(N i:ℚ)/(A*dyadicCutoff par.exponent (N i)); positivity
  · intro i hi; rw [weight,y.live S i hi.le]
    let cur := y.cur i
    let p := y.pair i
    have nw := (lt_of_not_ge (test i hi).1).le
    have eq (v : Fin n) :
        incrementError X.cfg i cur.arrays (TrainingTest.liveGraph i cur) X.score
          (clockBatch X.reference cur.unread X.code p (fun _=>none)) (X.tolerance i) v =
        observedError x.H (TrainingTest.liveGraph i cur) x.code y.cfg.radius y.cfg.support y.cfg.score
          (y.cfg.referenceRate i) (y.cfg.candidateRate i) (x.accuracy i) v p :=
      increment_error_eq par R d rule N size D i (pos i) cur.arrays H cur.unread (y.simple simple i) code p
        (fun _=>none) (x.accuracy i) v
    change ∑ v,X.weight v*(if incrementError X.cfg i cur.arrays (TrainingTest.liveGraph i cur) X.score
      (clockBatch X.reference cur.unread X.code p (fun _=>none)) (X.tolerance i) v then 1 else 0) ≤ X.cost i at nw
    simp_rw [eq] at nw
    exact nw
  · intro i hi; rw [weight,y.live S i hi]
    exact (status i hi).budget
  · intro i hi
    have good := (test i hi).2
    have passed := lt_of_not_ge (fun h => good (Or.inr h))
    apply le_trans _ passed.le
    change ((lowRemovalSet (y.postGraph i) (thirdGraph y.cfg y.batch i) (D i) (y.cfg.degreeLimit i)).card:ℝ)≤_
    rw [thirdGraph,←y.arrays i]
    exact le_rfl

/-- The third-window test uses twice the exponent of the numerical
low-degree allowance. -/
theorem low_weaken {r : ℝ} (hr : 0≤r) {K j : ℕ} (positive : 0<K) :
    r/(K:ℝ)^(2*j) ≤ r/(K:ℝ)^j := by
  have one : (1:ℝ)≤K := by exact_mod_cast positive
  exact div_le_div_of_nonneg_left hr (pow_pos (zero_lt_one.trans_le one) _) (pow_le_pow_right₀ one (by omega))

end MatchingPTAS.Acquisition
