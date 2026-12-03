import MatchingPTAS.WeightOnlineReceipt
import MatchingPTAS.WeightPackedInput

/-! The random-order matching approximation scheme. Its executable takes
the stream of binary fractions; its time and space guarantees are expressed
in terms of the largest input field observed during that stream. -/
noncomputable section
namespace MatchingPTAS
open Resources Resources.Serial UnknownLength WeightBlocks

theorem random_order_matching_ptas (ε : ℝ) (positive : 0<ε) (small : ε<1) :
    ∃(Cs Ct : ℝ)(ds dt : ℕ),0<Cs ∧ 0<Ct ∧ ∀n : ℕ,0<n → ∀δ : ℝ,0<δ → δ≤1 →
      ∃p : StreamingProgram n,OnlineGuarantee p p.runInput ε δ Cs Ct ds dt := by
  obtain ⟨s,t,d,e,hs,ht,choice⟩:=streaming_matching_ptas ε positive small
  obtain ⟨Cs,Ct,cs,ct,online⟩:=online_guarantee_of_receipt (ε:=ε) (ds:=d) (dt:=e) 38 hs ht
  refine ⟨Cs,Ct,d,max e (d+4),cs,ct,?_⟩
  intro n hn δ hd h1
  obtain ⟨p,program⟩:=choice n hn δ hd h1
  refine ⟨p,online n δ p p.runInput hn hd h1 program ?_⟩
  constructor
  · intro xs B width;exact (p.packed_receipt hn xs B width).1
  · intro xs B width z hz
    obtain ⟨f,hf,value,work,peak⟩:=(p.packed_receipt hn xs B width).2 z hz
    exact ⟨f,hf,value,peak,work⟩

end MatchingPTAS
