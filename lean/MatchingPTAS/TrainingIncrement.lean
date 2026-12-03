import MatchingPTAS.AcquisitionParameters
import MatchingPTAS.TrainingRun

/-! The failure probability charged to an estimation window concerns the
change in the stored array itself. The comparison is with the sum of the
true eligibility scores of the vertex's remaining active neighbors. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LoadTransfer Concentration LocalPatterns

def trainingConfig (a : ScoreParameters) (R d : ℕ) (rule : Fin n → Finset (Edge n) → ℚ)
    (N : ℕ → ℕ) (size D : ℕ → ℚ) : Config n :=
  let rate := fun i => 1/(dyadicCutoff a.exponent (N i):ℚ)
  ⟨R+2,a.support,rootedSquare a.polynomial R ((1+2*d)^R*d) rule,rate,rate,size,fun i => rate i * D i/2⟩

def incrementError (cfg : Config n) (i : ℕ) (s : State n) (J : Finset (Edge n)) (h : Fin n → ℝ)
    (batch : Batch n) (tol : ℝ) (v : Fin n) : Bool :=
  decide (tol ≤ |((balances cfg i s batch)[v.val]:ℝ) - (s.total[v.val]:ℝ) -
    (cfg.size i:ℝ)*neighborLoad J h v|)

theorem increment_error_eq (a : ScoreParameters) (R d : ℕ) (rule : Fin n → Finset (Edge n) → ℚ)
    (N : ℕ → ℕ) (size D : ℕ → ℚ) (i : ℕ) (pos : 0<size i) (s : State n)
    (H : Finset (Edge n)) (xs : List (Edge n)) (simple : xs.Nodup) (code : Edge n ↪ Fin m)
    (pair third : Fin m → Option Bool) (u : ℚ) (v : Fin n) :
    let cfg := trainingConfig a R d rule N size D
    let J := internalEdges xs.toFinset (active s i)
    let h := fun w => score a.polynomial R d H w (rule w)
    incrementError cfg i s J h (clockBatch H xs code pair third) ((size i:ℝ)*u) v =
      observedError H J code cfg.radius cfg.support cfg.score (cfg.referenceRate i) (cfg.candidateRate i) u v pair := by
  intro cfg J h
  let Z := observedNeighborEstimate (stageReference H code pair) (stageCandidate J code pair) v cfg.radius
    cfg.support cfg.score (cfg.referenceRate i) (cfg.candidateRate i)
  let T := ∑ e∈incident J v,cfg.score (opposite e v) H
  have target : neighborLoad J h v=(T:ℝ) := by
    rw [neighborLoad_edges];dsimp only [T];push_cast
    apply sum_congr rfl
    intro e _
    simp only [cfg,trainingConfig,rootedSquare,h,score,Rat.cast_pow]
  have bal : (balances cfg i s (clockBatch H xs code pair third))[v.val] = s.total[v.val]+size i*Z :=
    clock_balances cfg i s H xs simple code pair third v
  have obs : incrementError cfg i s J h (clockBatch H xs code pair third) ((size i:ℝ)*u) v =
      decide ((size i:ℝ)*u≤|(size i:ℝ)*((Z:ℝ)-T)|) := by
    unfold incrementError
    rw [target,bal]
    push_cast
    change decide (_ ≤ |(s.total[v.val]:ℝ)+(size i:ℝ)*Z-s.total[v.val]-(size i:ℝ)*T|) = _
    rw [show (s.total[v.val]:ℝ)+(size i:ℝ)*Z-s.total[v.val]-(size i:ℝ)*T=(size i:ℝ)*((Z:ℝ)-T) by ring]
  rw [obs,abs_mul,abs_of_pos (show 0<(size i:ℝ) by exact_mod_cast pos)]
  unfold observedError
  change decide ((size i:ℝ)*(u:ℝ) ≤ (size i:ℝ)*|(Z:ℝ)-(T:ℝ)|) = decide (u≤|Z-T|)
  congr 1
  rw [mul_le_mul_iff_right₀ (show 0<(size i:ℝ) by exact_mod_cast pos)]
  exact_mod_cast (rfl : (u≤|Z-T|)=(u≤|Z-T|))

theorem stored_increment_tail (a : ScoreParameters) (R d j ℓ : ℕ) (r : ℝ)
    (rule : Fin n → Finset (Edge n) → ℚ) (N : ℕ → ℕ) (size D : ℕ → ℚ) (i : ℕ) (pos : 0<size i)
    (s : State n) (H : Finset (Edge n)) (xs : List (Edge n)) (simple : xs.Nodup)
    (code : Edge n ↪ Fin m) (A : ℚ) {T : Type} (rest : Fin m → Finset T) (phase : Fin m → T → Option Bool)
    (third : (Fin m → T) → Fin m → Option Bool)
    (bound : stageTail a R d j (N i) ℓ r H (internalEdges xs.toFinset (active s i)) rule code A rest phase) :
    let cfg := trainingConfig a R d rule N size D
    let J := internalEdges xs.toFinset (active s i)
    let h := fun w => score a.polynomial R d H w (rule w)
    let tol := (size i:ℝ)*((N i:ℚ)/(A*dyadicCutoff a.exponent (N i)):ℚ)
    let W := EndpointSample.stageWeight a.polynomial R d H rule
    (∑ ω∈Fintype.piFinset rest, if a.outlierBound*r/(N i:ℝ)^j ≤
      ∑ v, W v*(if incrementError cfg i s J h (clockBatch H xs code (fun k => phase k (ω k)) (third ω)) tol v then 1 else 0)
      then (1:ℝ) else 0)/(Fintype.piFinset rest).card ≤ (1+2*n)*Real.exp (-(ℓ:ℝ)) := by
  intro cfg J h tol W
  let q : ℚ := 1/dyadicCutoff a.exponent (N i)
  let u : ℚ := (N i:ℚ)/(A*dyadicCutoff a.exponent (N i))
  have identify (ω : Fin m → T) (v : Fin n) :
      incrementError cfg i s J h (clockBatch H xs code (fun k => phase k (ω k)) (third ω)) tol v =
      observedError H J code (R+2) a.support cfg.score q q u v (fun k => phase k (ω k)) :=
    increment_error_eq a R d rule N size D i pos s H xs simple code _ _ u v
  simp_rw [identify]
  exact bound

end MatchingPTAS.SamplingDriver
