import MatchingPTAS.WeightOriginalPathBounds
import MatchingPTAS.WeightOriginalFinishCost
import MatchingPTAS.WeightTerminalSpace
import MatchingPTAS.WeightSearchPolynomial

/-! Bounds for the incoming original-weight records followed by the child
searches and exact comparisons. All polynomials are chosen before the graph
and its weight precision. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial ReportArrays

theorem complete_cost {b : ℕ} (hb : 1<b) (L Z d : ℕ) (store fee : Polynomial ℕ) :
    ∃space time : Polynomial ℕ,∀n h B m a r len,0<n→len≤n*n→
      let Λ:=logBudget n h
      let S:=n*store.eval Λ
      let W:=fee.eval (n+Λ+1)
      let saved:=originalResident b B n S Λ m
      let pool:=jointBits b B n h Λ r a+64*(1+n*(B+2))+64
      let scan:=originalScoreWork b B n Λ (B+1) m
      let traffic:=(m+2*(b+1)*(n+1)*(m+1))*(2*Λ+2*B+1)
      let eof:=routedLimit b n*arrayReturnWork n (b^b) Λ r a+outerWorkLimit b B n Λ+scan+traffic
      m≤Z*n*Λ^d → a≤Z*n*Λ^d → r≤L →
      max (saved+(13*B+5+2*Λ)+originalPeak b B n S S Λ m) (saved+pool)≤n*(B+Λ)*space.eval Λ ∧
      len*(inputWork B Λ+originalArrival b B n W Λ m)+eof≤time.eval (n+B+Λ+1) := by
  obtain ⟨memory,steps,online⟩:=original_path_bounds hb Z d store fee
  obtain ⟨p,search⟩:=public_search_time (b^b) L
  obtain ⟨q,finish⟩:=original_finish_cost b L Z d (fun n v r a=>arrayReturnWork n (b^b) v r a) p search
  obtain ⟨C,area⟩:=public_terminal_space b L hb
  let extra : Polynomial ℕ:=Polynomial.C C*Polynomial.X*(Polynomial.C Z*Polynomial.X^d+1)
  refine ⟨memory+extra,steps+q,?_⟩
  intro n h B m a r len hn count Λ S W saved pool scan traffic eof rows raw rad
  obtain ⟨onlinePeak,work⟩:=online n h B m len hn count rows
  let U:=Z*Λ^d
  have larg : a≤n*U:=by simpa only [U,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using raw
  have widen : childSearchBits n Λ (b^b) r a ≤ childSearchBits n Λ (b^b) L a:=by
    have idx : indexBits (r^2*b^b) ≤ indexBits (L^2*b^b):=by unfold indexBits;gcongr
    unfold childSearchBits;gcongr <;> first | assumption | omega
  have addr : pool≤n*(B+Λ)*extra.eval Λ:=by
    apply le_trans _ ((area n h B U a hn larg).trans_eq (by simp [extra,U];ring))
    dsimp only [pool,jointBits];gcongr
  have done : eof≤q.eval (n+B+Λ+1):=finish n B h r m a rad rows raw
  constructor
  · rw [Polynomial.eval_add,Nat.mul_add]
    apply max_le
    · exact onlinePeak.trans (Nat.le_add_right ..)
    · have held : saved≤saved+(13*B+5+2*Λ)+originalPeak b B n S S Λ m:=by omega
      exact Nat.add_le_add (held.trans onlinePeak) addr
  · simpa only [Polynomial.eval_add] using Nat.add_le_add work done

end MatchingPTAS.WeightBlocks
