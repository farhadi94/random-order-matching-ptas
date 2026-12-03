import MatchingPTAS.WeightRouterEOFRender

/-! Direct comparison with the set-based render circuit. This proof can
choose any occurrence for a repeated rational label. The executable
occurrence scan itself never searches for such a representative. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks.ReportArrays
open Finset Resources Resources.Serial
variable {b n v : ℕ} {u:Packet b n} (a:ReportArrays u)

private theorem has_origin (hb:1<b) (r:Record n) (h:r∈a.offers hb) :
    ∃p∈a.reports,rescale b hb p.1 p.2=r:=List.mem_map.mp h

def representative (hb:1<b) (r:Record n) : WithGates (Word a.outputWidth×Word a.outputWidth) :=
  if h:r∈a.offers hb then a.wordOffer (a.has_origin hb r h).choose
  else ⟨(zero _,fromNat _ 1),0⟩

theorem agrees_with_render_circuit (hb:1<b) (hn:0<n) (B:ℕ) (G:GraphInput n) (fits:∀x∈G.records,recordBound B x)
    (A:Labeled n) (matchA:AlwaysMatching A) (seen:u∈(packets G b A).support) (ids:n≤2^v)
    (edges:∀E:Finset (Edge n),EnumRows E) :
    let work:=fun E=>scoreCandidate ids (a.representative hb) (a.offers hb) (edges E).rows
    let witness:=selectBest work (∅::choices u.keys (lookup u))
    ((a.finishArrays ids).result.getD []).toFinset=witness.result.getD ∅ := by
  intro work witness
  have pw:1<2^a.outputWidth:=Nat.one_lt_two_pow (by dsimp [outputWidth];omega)
  let cap:=offerGates b (indexBits (b^b)) a.exponentLimit
  have valid (r) (h:r∈a.offers hb) : let z:=a.representative hb r
      labelValue z.result=r.weight ∧ 0<val z.result.2 ∧ z.gates≤cap:=by
    rw [representative,dif_pos h]
    obtain ⟨inside,value⟩:=(a.has_origin hb r h).choose_spec
    have physical:=a.word_offer hb hn B G fits A matchA seen _ inside
    exact ⟨physical.1.trans (congrArg Record.weight value),physical.2⟩
  have ref:=render_circuit ids hb pw u (a.offers hb) (a.offers_correct hb) (a.representative hb) cap valid edges
  exact (a.physical_render hb hn B G fits A matchA seen ids).1.trans ref.1.symm

end MatchingPTAS.WeightBlocks.ReportArrays
