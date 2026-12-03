import MatchingPTAS.WeightRouterEOFFairRows

/-! The physical traversal order may depend on the complete prior run.
The output-law equality only uses the packet marginal, and consequently
remains valid for such coupled report arrays. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Finset Resources UnknownLength
variable {n b v : ℕ}

theorem array_output_law (hb:1<b) (hn:0<n) (B:ℕ) (G:GraphInput n) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (matching:AlwaysMatching A) (ids:n≤2^v) (μ:PMF (Σu:Packet b n,ReportArrays u))
    (packetsLaw:μ.map Sigma.fst=packets G b A) :
    μ.map (fun v=>((v.2.finishArrays ids).result.getD []).toFinset)=(machine b hb A).output G := by
  rw [machine_output,←packetsLaw,PMF.map_comp]
  apply WeightSparseBank.on_support_public
  intro x ox
  have yes:x.1∈(packets G b A).support:=packetsLaw ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨x,ox,rfl⟩
  exact congrArg PMF.pure (x.2.physical_render hb hn B G fit A matching yes ids).1

end MatchingPTAS.WeightBlocks

namespace MatchingPTAS.CausalCall
open Finset WeightBlocks Resources
theorem fair_arrays_output {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold shortRadius endRadius attempts B v:ℕ) (hn:0<n)
    (G:GraphInput n) (fit:∀x∈G.records,recordBound B x) (ids:n≤2^v) :
    let A:=routedFairChild t hb I n h Q threshold shortRadius endRadius attempts
    let big:=fun N=>t.fairLabeled I n (h+1) Q N attempts inputUnits
    ∀μ:PMF (Σu:Packet b n,ReportArrays u), μ.map Sigma.fst=packets G b A →
      μ.map (fun z=>((z.2.finishArrays ids).result.getD []).toFinset)=(wrapped hb n threshold shortRadius endRadius h big).output G := by
  intro A big μ law
  exact array_output_law (by omega) hn B G fit A (routed_fair_matching t hb I n h Q threshold shortRadius endRadius attempts) ids μ law
end MatchingPTAS.CausalCall
