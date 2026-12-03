import MatchingPTAS.WeightOutputFeasible
import MatchingPTAS.ResourceOriginalWeights

/-! Section 6 compares the merged matchings using their original weights.
The deterministic comparison below is pointwise on the terminal reports,
so it preserves the confidence bound on the very same random runs. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Finset UnknownLength

/-- The comparisons use the weights attached to the reported edges. -/
def originalWinner {n b : ℕ} (w : Edge n → ℚ) (p : Packet b n) :=
  WeightDecoded.heaviest w (choices p.keys (lookup p))

private theorem candidate_feasible {n b : ℕ} (G : GraphInput n) (A : Labeled n)
    (p : Packet b n) (hp : p ∈ (packets G b A).support) (M : Finset (Edge n))
    (member : M ∈ ∅ :: choices p.keys (lookup p)) : Feasible G.edges M := by
  rcases List.mem_cons.mp member with empty | offset
  · subst M
    exact ⟨empty_subset _,isMatching_empty⟩
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp offset
  refine ⟨?_,(WeightModel.matching_iff _).mp (WeightMerge.greedy_matching _ _)⟩
  intro e he
  have stored:=WeightMerge.greedy_sub WeightModel.ends (edgeList p.keys (lookup p) i) he
  obtain ⟨z,hz,eq⟩:=List.mem_map.mp (List.mem_toFinset.mp stored)
  obtain ⟨k,hk,_,x,hx,tag⟩:=(tag_mem _ _ _ _).mp hz
  have seen:=packet_marginal G A k ((packet_keys G A p hp) ▸ hk)
  have obs : lookup p k ∈ (labeledOutput A (input G b k.1 k.2)).support:=
    seen ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨p,hp,rfl⟩
  have source:=output_retained A (input G b k.1 k.2) _ obs hx
  have row:=((input G b k.1 k.2).mem_records x).mp source
  have orig : x.edge∈G.edges:=(mem_filter.mp row.1).1
  have same : x.edge=e:=(congrArg Prod.fst tag).trans eq
  exact same ▸ orig

theorem original_winner_dominates {n b : ℕ} (hb : 1<b) (w : Edge n → ℚ) (p : Packet b n) :
    weight w (render hb p) ≤ weight w (originalWinner w p) := by
  let ls:=choices p.keys (lookup p)
  have member : render hb p ∈ ∅ :: ls:=(WeightDecoded.heaviest_spec (WeightDecoded.lower (offered hb p.keys (lookup p))) ls).1
  change _ ≤ weight w (((∅::ls).argmax (weight w)).getD ∅)
  cases h : (∅::ls).argmax (weight w) with
  | none=>simp [List.argmax_eq_none] at h
  | some m=>exact List.le_of_mem_argmax member (show m∈(∅::ls).argmax (weight w) from h)

theorem original_winner_confidence {n b : ℕ} (hb : 1<b) (G : GraphInput n) (A : Labeled n) (ε : ℝ) :
    let μ:=packets G b A
    let answer:=μ.map (originalWinner G.w)
    (∀M∈answer.support,Feasible G.edges M) ∧
      ((machine b hb A).successProbability G ε).toReal ≤ (answer.toOuterMeasure {M | G.good ε M}).toReal := by
  intro μ answer
  have feasible (p) (hp : p∈μ.support) :=
    candidate_feasible G A p hp _ (WeightDecoded.heaviest_spec G.w (choices p.keys (lookup p))).1
  constructor
  · intro M hM
    obtain ⟨p,hp,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hM
    exact feasible p hp
  · unfold OnePass.successProbability
    rw [machine_output,PMF.toOuterMeasure_map_apply]
    change _ ≤ ((μ.map _).toOuterMeasure _).toReal
    rw [PMF.toOuterMeasure_map_apply]
    apply ENNReal.toReal_mono
    · rw [PMF.toOuterMeasure_apply];exact μ.tsum_coe_indicator_ne_top _
    apply μ.toOuterMeasure_mono
    intro p hp
    exact ⟨feasible p hp.2,hp.1.2.trans (by exact_mod_cast original_winner_dominates hb G.w p)⟩

end MatchingPTAS.WeightBlocks
