import MatchingPTAS.SamplingCall

/-! # The online coin bias is independent of the future suffix identities -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Sampling
variable {n : ℕ}

def biasFromStamps (N : ℕ) (stamps : Vector ℕ n) (a : ℕ → ℚ) (e : Edge n) : ℚ :=
  let st := fun v : Fin n => stamps[v.val]
  if N ≤ st e.lo ∧ N ≤ st e.hi then 1 else min 1 (departureMass N st a e)

/-- Finish training once and retain its stamp vector. This creates a coin
function that consumes only the current arrival and the fixed stage rates. -/
def arrivalBias (cfg : Config n) (N : ℕ) (b : ℕ → Batch n) : Edge n → ℚ :=
  biasFromStamps N (run cfg b N).stamp cfg.size

theorem rule_eq_visible (cfg : Config n) (N : ℕ) (d : Input n) (e : Edge n) :
    rule cfg N d e = if e ∈ d.suffix.toFinset then arrivalBias cfg N d.training e else 0 := by
  by_cases he : e ∈ d.suffix.toFinset
  · have eq : e ∈ internalEdges d.suffix.toFinset (activeVertices (SamplingDriver.exit cfg d.training N) N) ↔
        N ≤ SamplingDriver.exit cfg d.training N e.lo ∧ N ≤ SamplingDriver.exit cfg d.training N e.hi := by
      simp only [internalEdges,activeVertices,Finset.mem_filter,Finset.mem_univ,true_and,he]
    simp only [rule,departureHash,if_pos he,arrivalBias,biasFromStamps]
    exact if_congr eq rfl rfl
  · simp only [rule,departureHash,if_neg he]

theorem mask_same_returned (d : Input n) (L : ℕ) (z : Edge n → Bool) :
    returned L d (fun e => z e && decide (e ∈ d.suffix.toFinset)) = returned L d z := by
  have equal : d.suffix.toFinset.filter (fun e => (z e && decide (e ∈ d.suffix.toFinset))=true) = d.suffix.toFinset.filter (fun e => z e) := by
    ext e; simp; tauto
  unfold returned; rw [archive_exact,archive_exact,equal]

/-- The output distribution for the implementable per-arrival rate equals
the analytical product kernel that assigns zero probability to absent labels.
This holds for every observable of the very same archived original graph. -/
theorem visible_output_law (cfg : Config n) (N : ℕ) (d : Input n) (L : ℕ) (f : Finset (Edge n) → ℚ) :
    mean (arrivalBias cfg N d.training) (fun z => f (returned L d z)) =
      mean (rule cfg N d) (fun z => f (returned L d z)) := by
  have eq := masked_law d.suffix.toFinset (arrivalBias cfg N d.training) (fun z => f (returned L d z))
  simp_rw [mask_same_returned] at eq
  have hv : rule cfg N d = fun e => if e ∈ d.suffix.toFinset then arrivalBias cfg N d.training e else 0 := funext (rule_eq_visible cfg N d)
  rw [hv]; exact eq

def rawSelected (d : Input n) (z : Edge n → Bool) := d.suffix.toFinset.filter (fun e => z e)

theorem masked_rawSelected (d : Input n) (z : Edge n → Bool) :
    rawSelected d (fun e => z e && decide (e ∈ d.suffix.toFinset)) = rawSelected d z := by
  ext e; simp [rawSelected]; tauto

/-- Future calls may use the nominal coin-selected graph; this paired law
therefore also transfers the raw pre-cap overflow event. -/
theorem visible_pair_law (cfg : Config n) (N : ℕ) (d : Input n) (L : ℕ) (f : Finset (Edge n) → Finset (Edge n) → ℚ) :
    mean (arrivalBias cfg N d.training) (fun z => f (returned L d z) (rawSelected d z)) =
      mean (rule cfg N d) (fun z => f (returned L d z) (rawSelected d z)) := by
  have eq := masked_law d.suffix.toFinset (arrivalBias cfg N d.training) (fun z => f (returned L d z) (rawSelected d z))
  simp_rw [mask_same_returned,masked_rawSelected] at eq
  have hv : rule cfg N d = fun e => if e ∈ d.suffix.toFinset then arrivalBias cfg N d.training e else 0 := funext (rule_eq_visible cfg N d)
  rw [hv]; exact eq

end MatchingPTAS.Acquisition
