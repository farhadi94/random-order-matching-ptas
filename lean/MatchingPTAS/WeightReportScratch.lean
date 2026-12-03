import MatchingPTAS.WeightRouterEOFWords
import MatchingPTAS.WeightPublicScratch
import MatchingPTAS.ResourceSerialCompareSpace

/-! Peak arithmetic precision for supported output packets. The common
width used at EOF is computed from the actual active keys. Its analysis
may use the maximum input precision. -/
namespace MatchingPTAS.WeightBlocks.ReportArrays
open Resources Resources.Serial
variable {n b : ℕ} {u : Packet b n} (a : ReportArrays u)

theorem output_width_bound (hb : 1<b) (B : ℕ) (G : GraphInput n)
    (fit : ∀x∈G.records,recordBound B x) (A : Labeled n) (seen : u∈(packets G b A).support) :
    a.outputWidth≤decodedWidth b B := by
  have iw : indexBits (b^b)≤b^b := Nat.log_lt_self 2 (pow_ne_zero _ (by omega))
  have e := Nat.mul_le_mul_left b (a.limit_bounded hb B G fit A seen)
  simp only [outputWidth,power_width,decodedWidth,Nat.mul_comm a.exponentLimit b]
  omega

theorem physical_sum_space {α : Type} (hb : 1<b) (hn : 0<n) (B h : ℕ) (G : GraphInput n)
    (fit : ∀x∈G.records,recordBound B x) (A : Labeled n) (live : u∈(packets G b A).support)
    (get : α→WithGates (Word a.outputWidth × Word a.outputWidth)) (visited : List α) (more : visited.length<n) :
    let Λ := logBudget n h
    let x := (scanScore get visited zeroRatio 0).result
    10*(x.width+a.outputWidth+1)+4 ≤ (10*(b^b+b*b+2*b+3)+14)*n*(B+Λ) := by
  have iw := a.output_width_bound hb B G fit A live
  let Λ:=logBudget n h
  let C:=b^b+b*b+2*b+3
  have positive : 0<Λ := Nat.succ_pos _
  have digits : a.outputWidth+1≤C*(B+Λ) := (Nat.succ_le_succ iw).trans
    ((decoded_register_width b B).trans (Nat.mul_le_mul_left _ (by omega)))
  have wide := Nat.mul_le_mul_left n digits
  have tall : 1≤n*(B+Λ) := Nat.mul_pos hn (by omega)
  apply (score_run_storage get visited n more).trans
  change 10*(1+n*(a.outputWidth+1))+4≤(10*C+14)*n*(B+Λ)
  nlinarith only [wide,tall]

theorem final_comparison_space (hb : 1<b) (hn : 0<n) (B h : ℕ) (G : GraphInput n)
    (fit : ∀x∈G.records,recordBound B x) (A : Labeled n) (live : u∈(packets G b A).support)
    (p q : Resources.Serial.Fraction) (ps : p.width≤1+n*(a.outputWidth+1))
    (qs : q.width≤1+n*(a.outputWidth+1)) :
    (measuredCompare p q).peak≤(16*(b^b+b*b+2*b+3)+19)*n*(B+logBudget n h) := by
  let Λ:=logBudget n h
  let C:=b^b+b*b+2*b+3
  have positive : 0<Λ:=Nat.succ_pos _
  have digits : a.outputWidth+1≤C*(B+Λ) := (Nat.succ_le_succ (a.output_width_bound hb B G fit A live)).trans
    ((decoded_register_width b B).trans (Nat.mul_le_mul_left _ (by omega)))
  have wide:=Nat.mul_le_mul_left n digits
  have tall : 1≤n*(B+Λ):=Nat.mul_pos hn (by omega)
  apply (measured_compare p q).2.trans
  change 8*(p.width+q.width)+3≤(16*C+19)*n*(B+Λ)
  nlinarith only [ps,qs,wide,tall]

end MatchingPTAS.WeightBlocks.ReportArrays
