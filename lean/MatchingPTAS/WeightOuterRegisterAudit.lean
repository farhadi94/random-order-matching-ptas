import MatchingPTAS.WeightOriginalRawScore
import MatchingPTAS.WeightRawPreparationPeak

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial Finset
variable {n b v:ℕ}

/-- One and the same reached raw table supplies the label buffer, matching
arrays and both operands at every comparison. For the saved rational words,
H is the width of the resident array, which may be the observed prefix bound. -/
theorem outer_register_audit {u:Packet b n} (a:ReportArrays u) (table:List (Key b×List (Record n)))
    (same:table=a.table) (hb:1<b) (hn:0<n) (ids:n≤2^v) (B H:ℕ)
    (G:GraphInput n) (fits:∀r∈G.records,recordBound B r) (A:Labeled n) (matching:AlwaysMatching A)
    (live:u∈(packets G b A).support) (rows:List (Record n)) (fields:∀r∈rows,recordBound H r) :
    let raw:=fusedPreparation ids table
    let result:=packedOriginalScore ids (storedDigits H) rows raw.result
    (∃s:ReportArrays.rawLists n (indexBits (b^b)) (routedLimit b n),
        s.val.map (fun row=>row.val.map Subtype.val)=table.map Prod.snd) ∧
    (∃s:matchedRows n b,s.val.map Subtype.val=raw.result) ∧
    raw.gates=a.preparationCost ids ∧
    result.run.result=(a.trueResult ids rows).result ∧
    result.run.gates≤(a.trueResult ids rows).gates+rows.length*(H*(2*(H+2)+3)) ∧
    result.peak≤32*(1+n*(H+2))+6*v+64:=by
  subst table
  obtain ⟨raw,prep,cost,bank,_⟩:=a.raw_preparation_fits hb hn ids G A matching live B fits
  obtain ⟨_,same,budget,room⟩:=a.observed_true_score ids hn rows H fields
  dsimp only
  refine ⟨raw,bank,cost,?_⟩
  rw [prep];exact ⟨same,budget,room⟩

theorem endpoint_wire_headroom (hn:0<n) (v W R m:ℕ) : 6*v≤listScratchBits n v W R m:=by
  have o:1≤n+m+R^2+1:=by omega
  have p:=Nat.le_mul_of_pos_right (6*(2*v+1)) o
  dsimp [listScratchBits];omega

end MatchingPTAS.WeightBlocks
