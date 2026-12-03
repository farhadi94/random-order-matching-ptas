import MatchingPTAS.SamplingDriverLoads
import MatchingPTAS.SamplingScaleBudget

/-! # Aggregate error ledger from one-stage sampling events -/
noncomputable section
namespace MatchingPTAS.SamplingDriver
open Finset LoadTransfer
variable {n : ℕ}

theorem shrinking_stages (R : ℕ → Finset (Edge n)) (hR : Antitone R) (st : Fin n → ℕ) :
    Antitone (stageGraph R st) := by
  intro i j hij e he; obtain ⟨hr,hl,hh⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hR hij hr,mem_filter.mpr ⟨mem_univ _,hij.trans (mem_filter.mp hl).2⟩,
    mem_filter.mpr ⟨mem_univ _,hij.trans (mem_filter.mp hh).2⟩⟩

/-- The actual positive score at a vertex can grow by at most one allowed
geometric increment. This is determined before observing the signed estimator. -/
theorem driver_increment_bound (cfg : Config n) (b : ℕ → Batch n) (N : ℕ) (R : ℕ → Finset (Edge n)) (hR : Antitone R)
    (h : Fin n → ℝ) (hh : ∀ v, 0 ≤ h v) (a := fun i => (cfg.size i:ℝ))
    (ha : ∀ i, 0 ≤ a i) (θ : ℝ) (hθ : 0 ≤ θ)
    (schedule : ∀ i, a i = a 0+θ*prefixLoad a i) (init : a 0*(∑ v, h v) ≤ θ) (v : Fin n) (i : ℕ) :
    let G := stageGraph R (exit cfg b N)
    a i*neighborLoad (G i) h v ≤ θ*(1+load i G a h v) := by
  let G := stageGraph R (exit cfg b N)
  let g i := neighborLoad (G i) h v
  have one (j : ℕ) : g j ≤ ∑ w, h w := by
    apply Finset.sum_le_sum; intro w _; split <;> first | exact le_rfl | exact hh w
  have first (j : ℕ) : a 0*g j ≤ θ := (mul_le_mul_of_nonneg_left (one j) (ha 0)).trans init
  have down : Antitone g := fun i j hij => neighborLoad_antitone (shrinking_stages R hR _ hij) h hh v
  exact increment_bound a g θ hθ ha schedule first down i

/-- Indicator domination transported to one stage's physical neighbor sum. -/
theorem neighbor_indicator_le (G : Finset (Edge n)) (C : Finset (Fin n)) (h : Fin n → ℝ) (dom : ∀ v, eligible C v ≤ 2*h v) (v : Fin n) :
    neighborLoad G (eligible C) v ≤ 2*neighborLoad G h v := by
  unfold neighborLoad; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro w _
  split <;> first | exact dom w | simp

/-- One application of the first-failure ledger to the very same physical
training state. Its premises are one-stage raw error and high-degree budgets. -/
theorem driver_failure_ledger (cfg : Config n) (b : ℕ → Batch n) (N : ℕ) (R : ℕ → Finset (Edge n))
    (a := fun i => (cfg.size i:ℝ)) (ha : ∀ i, 0 ≤ a i) (h : Fin n → ℝ) (C : Finset (Fin n))
    (dom : ∀ w, eligible C w ≤ 2*h w) (bad : ℕ → Finset (Fin n)) (W : Fin n → ℝ) (nw : ∀ v, 0 ≤ W v)
    (θ : ℝ) (hθ : 0 ≤ θ) (tol D costs tails : ℕ → ℝ) (htol : ∀ i, 0 ≤ tol i) (hD : ∀ i, 0 ≤ D i)
    (inc : ∀ v i, i < N → a i*neighborLoad (stageGraph R (exit cfg b N) i) h v ≤ θ*(1+load i (stageGraph R (exit cfg b N)) a h v))
    (accurate : ∀ v i, i < N → v ∉ bad i → |a i*neighborLoad (stageGraph R (exit cfg b N) i) h v-observedIncrement cfg b v i| ≤ tol i)
    (oneStage : ∀ i < N, ∑ v ∈ bad i, W v ≤ costs i)
    (overscale : ∀ i < N, ∑ v, W v*(if D i < neighborLoad (stageGraph R (exit cfg b N) i) (fun _ => 1) v then neighborLoad (stageGraph R (exit cfg b N) i) (fun _ => 1) v else 0) ≤ tails i) :
    let G := stageGraph R (exit cfg b N)
    let cap := 2*(1+prefixLoad tol N+θ*(2+prefixLoad tol N))
    ∑ v ∈ failures bad N, W v*(1+load N G a (eligible C) v) ≤
      (∑ i ∈ range N, costs i*(1+cap+tailAllowance a D N i)) + ∑ i ∈ range N, a i*tails i := by
  let G := stageGraph R (exit cfg b N)
  let raw i := neighborLoad (G i) (fun _ => 1)
  let el i := neighborLoad (G i) (eligible C)
  let M := 2*(1+prefixLoad tol N+θ*(2+prefixLoad tol N))
  have nraw (j : ℕ) (v : Fin n) : 0 ≤ raw j v := neighborLoad_nonneg _ _ (fun _ => zero_le_one) v
  have leRaw (j : ℕ) (v : Fin n) : el j v ≤ raw j v := by
    apply Finset.sum_le_sum; intro w _; dsimp only; by_cases adj : adjacent (G j) v w <;> simp [adj,eligible]; split <;> norm_num
  have nM : 0 ≤ M := by have htol' : 0 ≤ prefixLoad tol N := Finset.sum_nonneg (fun i _ => htol i); dsimp [M]; positivity
  have pre (v : Fin n) (hv : v ∈ failures bad N) : prefixLoad (fun j => a j*el j v) (firstFailure bad N v) ≤ M := by
    let truth j := a j*neighborLoad (G j) h v
    apply first_prefix_cap N bad v hv truth (observedIncrement cfg b v) tol (fun j => a j*el j v) θ hθ htol (accurate v) (inc v)
    · intro j hj nz
      exact live_before_neighbors cfg b R N h v j hj (mul_ne_zero_iff.mp nz).2
    · intro j; have hh := mul_le_mul_of_nonneg_left (neighbor_indicator_le (G j) C h dom v) (ha j)
      dsimp only [truth]; calc _ ≤ a j*(2*neighborLoad (G j) h v) := hh
                            _ = _ := by ring
  exact first_failure_load N bad W nw a D costs tails ha hD raw el nraw leRaw M nM pre oneStage overscale

end MatchingPTAS.SamplingDriver
