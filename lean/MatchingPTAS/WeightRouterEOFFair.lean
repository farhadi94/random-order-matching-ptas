import MatchingPTAS.WeightRouterEOFComplete
import MatchingPTAS.WeightRouterEOFTraffic
import MatchingPTAS.WeightFairAccuracy
import MatchingPTAS.WeightMergeSize

/-! The child used by the arbitrary-weight fair-bit machine includes
both the small-input controller and the unknown-horizon bank. All
terminal resource bounds apply to every child packet in its support. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Resources.Serial UnknownLength WeightBlocks

def routedFairChild {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold shortRadius endRadius attempts:ℕ) : Labeled n :=
  let big:=fun N=>t.fairLabeled I n (h+1) Q N attempts inputUnits
  let f:=1+(1/(b:ℝ))/(b^b:ℕ)
  have pos:1<f:=by
    have bpos:0<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
    dsimp [f];exact lt_add_of_pos_right _ (div_pos (by positivity) (by positivity))
  polyUnknown (byHorizon n threshold shortRadius (b^b) big) f pos (2*n*(b^b*b*level b n h)) endRadius (b^b)

theorem routed_fair_matching {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold shortRadius endRadius attempts:ℕ) :
    AlwaysMatching (routedFairChild t hb I n h Q threshold shortRadius endRadius attempts) := by
  apply poly_bank_matching;intro i
  apply by_horizon_matching
  intro j _
  exact t.fair_matching _ _ _ _ _ _ _

theorem wrapped_fair_output {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold shortRadius endRadius attempts:ℕ) (G:GraphInput n) :
    let big:=fun N=>t.fairLabeled I n (h+1) Q N attempts inputUnits
    let A:=routedFairChild t hb I n h Q threshold shortRadius endRadius attempts
    (wrapped hb n threshold shortRadius endRadius h big).output G=(packets G b A).map (render (by omega)) := by
  intro big A
  exact machine_output G _ A

theorem routed_fair_terminal {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold shortRadius endRadius attempts B v:ℕ) (hn:0<n) (G:GraphInput n)
    (fit:∀x∈G.records,recordBound B x) (ids:n≤2^v) :
    let A:=routedFairChild t hb I n h Q threshold shortRadius endRadius attempts
    ∀u∈(packets G b A).support,∀a:ReportArrays u,let actual:=a.finishArrays ids
      ((actual.result.getD []).toFinset=render (by omega) u) ∧
      (scanExponent a.keys).gates+a.preparationCost ids+actual.gates≤ReportArrays.terminalGates b B n v ∧
      ((a.candidateRows ids).map List.length).sum≤(b+1)*n := by
  intro A u seen a
  exact a.terminal_circuit (by omega) hn B G fit A (routed_fair_matching t hb I n h Q threshold shortRadius endRadius attempts) seen ids

theorem routed_fair_buffers {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold shortRadius endRadius attempts B v:ℕ) (hn:0<n) (G:GraphInput n)
    (fit:∀x∈G.records,recordBound B x) (ids:n≤2^v) :
    let A:=routedFairChild t hb I n h Q threshold shortRadius endRadius attempts
    ∀u∈(packets G b A).support,∀a:ReportArrays u,
      a.trafficRows ids*ReportArrays.transferWidth b B n v ≤ ReportArrays.trafficBound b n*ReportArrays.transferWidth b B n v ∧
      ReportArrays.assemblyBits b B n v a.outputWidth≤
       (100*(b+indexBits (b^b)+2)^4)*(n+1)*(B+v+1)*(Nat.log b n+v+1) := by
  intro A u live a
  exact ⟨a.table_bit_work (by omega) hn B G A (routed_fair_matching t hb I n h Q threshold shortRadius endRadius attempts) live ids,
    a.buffer_space (by omega) B G fit A live v⟩

end MatchingPTAS.CausalCall
