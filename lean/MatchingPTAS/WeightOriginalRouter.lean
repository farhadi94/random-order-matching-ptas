import MatchingPTAS.WeightOriginalStream
import MatchingPTAS.WeightManuscriptPrecision
import MatchingPTAS.WeightRouterResidentKeys

/-! The manuscript's original-weight decoder is a one-pass algorithm.
Its end-of-stream comparison reads the weights carried with retained
identifiers. It achieves the same confidence guarantee on every graph. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open UnknownLength WeightSparseBank Finset
variable {n b : ℕ} {A : Labeled n} {D : ChildArrayDecoder A}

def originalRouter (hb : 1<b) (r : ResidentPlan D) : OnePass n :=
  keepOriginal (machine b hb A) (residentKeys r) (storedPacket D)

theorem original_router_law (hb : 1<b) (r : ResidentPlan D) (G : GraphInput n) :
    (originalRouter hb r).output G=(packets G b A).map (originalWinner G.w) := by
  let M:=machine b hb A
  have law:=keep_original_output M (residentKeys r) (storedPacket D) (by
    intro s hs
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hs
    exact resident_keys_empty r) (fun s x t h=>resident_keys_step r s x t h)
    (fun s T h=>candidate_keys r s T (List.mem_cons_of_mem _ h)) G
  refine law.trans ?_
  apply congrArg (PMF.map (originalWinner G.w))
  unfold packets reports
  apply congrArg (PMF.bind G.uniformOrder)
  funext xs
  have terminal : (report A : State (Key b) A.core.State → PMF (Packet b n))=
      fun s=>PMF.pure (storedPacket D s):=funext (report_of_rows D)
  rw [terminal]
  rfl

theorem original_router_confidence (hb : 1<b) (r : ResidentPlan D) (G : GraphInput n) (ε : ℝ) :
    (∀M∈((originalRouter hb r).output G).support,Feasible G.edges M) ∧
      ((machine b hb A).successProbability G ε).toReal≤((originalRouter hb r).successProbability G ε).toReal := by
  unfold OnePass.successProbability
  rw [original_router_law]
  exact original_winner_confidence hb G A ε

end MatchingPTAS.WeightBlocks

namespace MatchingPTAS.CausalCall
open Resources WeightBlocks UnknownLength

theorem original_weight_accuracy (ε : ℝ) (pos : 0<ε) (small : ε<1) :
    let b:=paperBase ε
    let hb:20≤b:=(paper_base ε pos small).1
    ∃(τ : ℚ)(t : TuningInput (b^b) τ)(short terminal : ℕ),∀need : ℕ,
      ∃Q R H K : ℕ,need≤Q ∧ ∀n : ℕ,0<n→∀δ : ℝ,0<δ→δ≤1→
      let h:=confidenceBits δ
      let T:=publicThreshold t t.rounds n (h+1) b (t.errorCount t.rounds)
      let attempts:=triesAt t b R H n h
      let r:=fairResidentPlan t hb t.rounds n h Q T short terminal attempts
      let A:=originalRouter (by omega : 1<b) r
      attempts≤K*logBudget n (h+1) ∧ ∀G : GraphInput n,
        (∀M∈(A.output G).support,Feasible G.edges M) ∧ 1-δ≤(A.successProbability G ε).toReal := by
  intro b hb
  obtain ⟨τ,t,s,e,configured⟩:=paper_precision ε pos small
  refine ⟨τ,t,s,e,?_⟩
  intro need
  obtain ⟨Q,R,H,K,guard,works⟩:=configured need
  refine ⟨Q,R,H,K,guard,?_⟩
  intro n hn δ hd one h T attempts r A
  obtain ⟨retry,approx⟩:=works n hn δ hd one
  refine ⟨retry,?_⟩
  intro G
  obtain ⟨valid,dominates⟩:=original_router_confidence (by omega : 1<b) r G ε
  exact ⟨valid,(approx G).2.trans dominates⟩

end MatchingPTAS.CausalCall
