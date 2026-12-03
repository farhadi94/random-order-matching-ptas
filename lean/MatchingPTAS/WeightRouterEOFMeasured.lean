import MatchingPTAS.WeightRouterEOFExecution
import MatchingPTAS.WeightReportScratch
import MatchingPTAS.WeightPhysicalScoring

/-! The terminal loops are evaluated in place. This combines the
physical scorer, input buffer movement, key sorting, greedy comparisons,
and rational registers at the level of one actual supported run. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks.ReportArrays
open Finset Resources Resources.Serial UnknownLength
variable {n b v:ℕ} {u:Packet b n} (a:ReportArrays u)

def sumRegisters (ids:n≤2^v) (es:List (Edge n)) :=
  scanScore (fun e=>scanPhysicalReports (fun p:Key b×Record n=>p.2.edge) ids e a.wordOffer a.reports) es zeroRatio 0

def measuredResult (ids:n≤2^v) :=
  (a.candidateRows ids).reverse.foldl (visitCandidate (a.sumRegisters ids)) ⟨none,0⟩

theorem measured_result (ids:n≤2^v) : a.measuredResult ids=a.finishArrays ids := by
  unfold measuredResult finishArrays
  rw [physical_winner]
  congr 1
  funext es
  exact physical_candidate_score _ _ _ _ _

theorem candidate_length (ids:n≤2^v) (xs:List (Edge n)) (yes:xs∈a.candidateRows ids) : xs.length≤n := by
  rcases List.mem_cons.mp yes with rfl|m
  · exact Nat.zero_le _
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp m
    rw [←greedy_loop_eq];exact greedy_register_edges ..

def cacheBuild := (a.reports.map (fun p=>(a.wordOffer p).gates)).sum

theorem cache_build (hb:1<b) (hn:0<n) (B:ℕ) (G:GraphInput n) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (matching:AlwaysMatching A) (seen:u∈(packets G b A).support) :
    a.cacheBuild ≤ (b*(b+Nat.log b n+1)*n)*offerGates b (indexBits (b^b)) (B+b) := by
  have each:=List.sum_le_card_nsmul (a.reports.map (fun p=>(a.wordOffer p).gates))
      (offerGates b (indexBits (b^b)) a.exponentLimit) (by
        intro z h;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h;exact (a.word_offer hb hn B G fit A matching seen _ hp).2.2)
  have size:a.reports.length≤b*(b+Nat.log b n+1)*n:=a.reports_length ▸ all_return_sizes A matching G u seen hn hb
  have limit:=a.limit_bounded hb B G fit A seen
  apply (show a.cacheBuild≤a.reports.length*offerGates b (indexBits (b^b)) a.exponentLimit by simpa [cacheBuild] using each).trans
  apply Nat.mul_le_mul size
  dsimp [offerGates];gcongr

def outerWork (ids:n≤2^v) (B:ℕ) :=
  (scanExponent a.keys).gates+a.preparationCost ids+(a.measuredResult ids).gates+
    a.cacheBuild+a.trafficRows ids*transferWidth b B n v

def outerWorkLimit (b B n v:ℕ) := terminalGates b B n v+
  (b*(b+Nat.log b n+1)*n)*offerGates b (indexBits (b^b)) (B+b)+trafficBound b n*transferWidth b B n v

def scoreBits := 32*(1+n*(a.outputWidth+1))+32

def outerBits (B v:ℕ) := assemblyBits b B n v a.outputWidth+a.scoreBits+16*arithmeticWidth b B (indexBits n)+16

def outerBitsLimit (b B n h v:ℕ) := 100*(b+indexBits (b^b)+2)^4*(n+1)*(B+v+1)*(Nat.log b n+v+1)+
  ((32*(b^b+b*b+2*b+3)+64)*n*(B+logBudget n h))+
  16*arithmeticWidth b B (indexBits n)+16

theorem score_registers (hn:0<n) (ids:n≤2^v) :
    (∀done:List (Edge n),done.length<n→
      10*((a.sumRegisters ids done).result.width+a.outputWidth+1)+4 ≤ a.scoreBits) ∧
    ∀x∈a.candidateRows ids,∀y∈a.candidateRows ids,
      (measuredCompare (a.sumRegisters ids x).result (a.sumRegisters ids y).result).peak≤a.scoreBits := by
  let U:=1+n*(a.outputWidth+1)
  have hcap (x:List (Edge n)) (hx:x∈a.candidateRows ids) : (a.sumRegisters ids x).result.width≤U:=by
    have h:=Nat.mul_le_mul_right (a.outputWidth+1) (a.candidate_length ids x hx)
    simp only [sumRegisters,scan_score_width,zeroRatio,U];omega
  refine ⟨?_,?_⟩
  · intro done more
    apply (score_run_storage _ done n more).trans
    dsimp only [scoreBits];omega
  · intro x hx y hy
    have px:=hcap x hx
    have py:=hcap y hy
    apply (measured_compare _ _).2.trans
    change _≤32*U+32;omega

theorem measured_outer (hb:1<b) (hn:0<n) (B h:ℕ) (G:GraphInput n) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (matching:AlwaysMatching A) (seen:u∈(packets G b A).support) (ids:n≤2^v) :
    ((a.measuredResult ids).result.getD []).toFinset=render hb u ∧
      a.outerWork ids B≤outerWorkLimit b B n v ∧ a.outerBits B v≤outerBitsLimit b B n h v := by
  have core:=a.terminal_circuit hb hn B G fit A matching seen ids
  have bits:=a.buffer_space hb B G fit A seen v
  have lim:=a.output_width_bound hb B G fit A seen
  let Λ:=logBudget n h
  let C:=b^b+b*b+2*b+3
  have c:0<Λ:=Nat.succ_pos _
  have width : a.outputWidth+1≤C*(B+Λ):=(Nat.succ_le_succ lim).trans
     ((decoded_register_width b B).trans (Nat.mul_le_mul_left _ (by omega)))
  have big:=Nat.mul_le_mul_left n width
  have pos:1≤n*(B+Λ):=Nat.mul_pos hn (by omega)
  have after:a.scoreBits≤(32*C+64)*n*(B+Λ):=by
    change 32*(1+n*(a.outputWidth+1))+32≤_
    nlinarith only [big,pos]
  refine ⟨(a.measured_result ids) ▸ core.1,?_,?_⟩
  · unfold outerWork outerWorkLimit
    rw [a.measured_result ids]
    exact Nat.add_le_add (Nat.add_le_add core.2.1 (a.cache_build hb hn B G fit A matching seen)) (a.table_bit_work hb hn B G A matching seen ids)
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add bits after) _) _

end MatchingPTAS.WeightBlocks.ReportArrays

namespace MatchingPTAS.CausalCall
open Finset Resources WeightBlocks
theorem measured_fair_terminal {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b)
    (I n h Q threshold shortRadius endRadius attempts B v:ℕ) (hn:0<n)
    (G:GraphInput n) (fit:∀x∈G.records,recordBound B x) (ids:n≤2^v) :
    let A:=routedFairChild t hb I n h Q threshold shortRadius endRadius attempts
    let D:=fairEOFDecoder t hb I n h Q threshold shortRadius endRadius attempts
    ∀z∈(endTables G b A D).support,
      ((z.2.measuredResult ids).result.getD []).toFinset=render (by omega) z.1 ∧
      z.2.outerWork ids B≤ReportArrays.outerWorkLimit b B n v ∧
      z.2.outerBits B v≤ReportArrays.outerBitsLimit b B n h v := by
  intro A D z yes
  have law:=end_tables (by omega:1<b) hn B G fit A D
  have pk:z.1∈(packets G b A).support:=law ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨z,yes,rfl⟩
  exact z.2.measured_outer (by omega) hn B h G fit A (routed_fair_matching t hb I n h Q threshold shortRadius endRadius attempts) pk ids
end MatchingPTAS.CausalCall
