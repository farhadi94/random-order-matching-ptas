import MatchingPTAS.SamplingArchiveSize

/-! # Computing a public suffix probability from two stored departure indices

The graph still present at stage start contains every final suffix edge. The
public active set at that stage consists of the vertices whose departure index
has not passed. These two facts identify the physical hash weight exactly.
-/
noncomputable section
namespace MatchingPTAS.LoadTransfer
open Finset LocalPatterns
variable {n : ℕ}

def activeVertices (exit : Fin n → ℕ) (i : ℕ) : Finset (Fin n) := univ.filter (fun v => i ≤ exit v)
def stageGraph (remaining : ℕ → Finset (Edge n)) (exit : Fin n → ℕ) (i : ℕ) :=
  internalEdges (remaining i) (activeVertices exit i)

theorem edge_active_iff (R : ℕ → Finset (Edge n)) (exit : Fin n → ℕ) (i : ℕ)
    (e : Edge n) (he : e ∈ R i) : e ∈ stageGraph R exit i ↔ i ≤ min (exit e.lo) (exit e.hi) := by
  simp [stageGraph,internalEdges,activeVertices,he]

/-- No active edge from the future must be kept during training. A suffix
arrival looks up its earlier departure and one cumulative stage-weight value. -/
theorem suffix_rate_lookup (N : ℕ) (R : ℕ → Finset (Edge n)) (exit : Fin n → ℕ) (a : ℕ → ℝ)
    (S : Finset (Edge n)) (unseen : ∀ i < N, S ⊆ R i) (e : Edge n) (he : e ∈ S) :
    edgeMass N (stageGraph R exit) a e = ∑ i ∈ range (min N (min (exit e.lo) (exit e.hi)+1)), a i := by
  classical
  let j := min (exit e.lo) (exit e.hi)
  have good (i : ℕ) (hi : i ∈ range N) : (if e ∈ stageGraph R exit i then a i else 0) = if i ≤ j then a i else 0 :=
    if_congr (edge_active_iff R exit i e (unseen i (mem_range.mp hi) he)) rfl rfl
  have cut : (range N).filter (fun i => i ≤ j) = range (min N (j+1)) := by
    ext i; simp only [mem_filter, mem_range, lt_min_iff]; omega
  unfold edgeMass; rw [Finset.sum_congr rfl good, ← Finset.sum_filter,cut]

/-- The paper's geometric update gives the required cumulative-rate cap at
every possible departure, including an early terminal stage. -/
theorem geometric_rate_cap (N j : ℕ) (u a : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (inc : ∀ i, a i=u (i+1)-u i)
    (mono : Monotone u) : ∑ i ∈ (range N).filter (fun i => i ≤ j), a i ≤ u (j+1) := by
  have cut : (range N).filter (fun i => i ≤ j) = range (min N (j+1)) := by
    ext i; simp only [mem_filter,mem_range,lt_min_iff]; omega
  rw [cut]; simp_rw [inc]; rw [Finset.sum_range_sub]
  linarith [mono (min_le_right N (j+1)),hu 0]

theorem outside_from_public_exits (N : ℕ) (R : ℕ → Finset (Edge n)) (exit : Fin n → ℕ)
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (S : Finset (Edge n)) (unseen : ∀ i ≤ N, S ⊆ R i)
    (U : Finset (Fin n)) (valid : ∀ v, exit v ≤ N)
    (D : ℕ → ℝ) (hD : ∀ i ≤ N, 0 < D i) (A : ℝ) (hA : 0 ≤ A)
    (rates : ∀ j ≤ N, ∑ i ∈ (range N).filter (fun i => i ≤ j), a i ≤ A/D j)
    (tail : ℕ → ℝ) (overscale : ∀ i ≤ N, ∑ v, (if D i < (incident (stageGraph R exit i) v).card then ((incident (stageGraph R exit i) v).card : ℝ) else 0) ≤ tail i) :
    ∑ e ∈ internalEdges S U, edgeMass N (stageGraph R exit) a e ≤ U.card*A + ∑ i ∈ range (N+1), (A/D i)*tail i := by
  apply outside_physical_mass N (stageGraph R exit) a ha S U exit valid _ _ D hD A hA rates tail overscale
  · intro e he i hi hm
    exact le_min_iff.mp ((edge_active_iff R exit i e (unseen i hi.le he)).mp hm)
  · intro e he
    let j := min (exit e.lo) (exit e.hi)
    have hj : j ≤ N := (min_le_left _ _).trans (valid e.lo)
    exact (edge_active_iff R exit j e (unseen j hj he)).mpr le_rfl

end MatchingPTAS.LoadTransfer
