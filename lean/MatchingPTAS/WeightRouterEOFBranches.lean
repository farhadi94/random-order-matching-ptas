import MatchingPTAS.WeightRouterEOFSelection

/-! Materializing the selected weighted labels uses the archive or
the small-input buffer which produced the decoded edge list. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial Finset UnknownLength
variable {n v : ℕ}

theorem buffer_selection (ids:n≤2^v) (B L W:ℕ) (xs:List (Record n)) (es:List (Edge n))
    (fit:∀x∈xs,recordBound B x) (one:es.Nodup) (decoded:es.toFinset=bufferAnswer L W xs) :
    let z:=lookupSelected ids B xs es
    z.result=chosenRows xs (bufferAnswer L W xs) ∧ z.result.length≤xs.length ∧
    z.gates≤xs.length^2*(12*v+6*B+9) := by
  have image_eq:edgeSet xs.toFinset=(xs.map Record.edge).toFinset:=by ext e;simp [edgeSet]
  have sub:= (buffer_feasible L W xs).1
  rw [image_eq,←decoded] at sub
  simpa only [decoded] using materialized_on_subset ids B xs es fit one sub

theorem archive_selection {k cap:ℕ} (ids:n≤2^v) (B L W:ℕ) (bank:Bank n k cap)
    (units:Record n→ℕ) (es:List (Edge n)) (fit:∀x∈retained bank,recordBound B x)
    (one:es.Nodup) (decoded:es.toFinset=finishBank bank units L W) :
    let xs:=retained bank
    let z:=lookupSelected ids B xs es
    z.result=chosenRows xs (finishBank bank units L W) ∧ z.result.length≤xs.length ∧
    z.gates≤xs.length^2*(12*v+6*B+9) := by
  have sub : Feasible (retainedGraph bank) (finishBank bank units L W) := by
    exact (decode_complete (retainedGraph bank) ∅ (retainedWeight bank units) L 0
      (fun M _ gap=>by
        have pos:(0:ℝ)≤(Improvement.value (retainedWeight bank units) M:ℝ):=by positivity
        simp only [Improvement.value,sum_empty,Nat.cast_zero,add_zero] at gap
        exact (not_lt_of_ge pos gap).elim) (W*n) ∅
      ⟨empty_subset _,by intro v e he;simp at he⟩ (by simp [Improvement.value]) (by norm_num)).1
  have incl:es.toFinset⊆((retained bank).map Record.edge).toFinset:=decoded ▸ sub.1
  simpa only [decoded] using materialized_on_subset ids B (retained bank) es fit one incl

end MatchingPTAS.WeightBlocks
