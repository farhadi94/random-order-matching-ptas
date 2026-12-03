import MatchingPTAS.WeightTerminalPolynomial
import MatchingPTAS.WeightPublicRowBudget

/-! The searches for the live weight blocks, the comparison of the true
weights, and transfers of the original rows have one fixed polynomial
bound even when the number of retained labels exceeds the vertex count. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial ReportArrays

theorem original_finish_cost (b R Z d : ℕ) (run : ℕ→ℕ→ℕ→ℕ→ℕ)
    (s : Polynomial ℕ) (search : ∀ n v r m x : ℕ, n ≤ x → v ≤ x → r ≤ R → m ≤ x → run n v r m ≤ s.eval x) :
    ∃p : Polynomial ℕ,∀n B h r m a,let Λ:=logBudget n h
      r≤R → m≤Z*n*Λ^d → a≤Z*n*Λ^d →
      b*(b+Nat.log b n+1)*run n Λ r a+outerWorkLimit b B n Λ+
        originalScoreWork b B n Λ (B+1) m+(m+2*(b+1)*(n+1)*(m+1))*(2*Λ+2*B+1)≤p.eval (n+B+Λ+1) := by
  obtain ⟨t,merge⟩:=public_terminal_time b R
  have sp : PolyCost (fun x=>s.eval x):=⟨s,fun _=>le_rfl⟩
  have tp : PolyCost (fun x=>t.eval x):=⟨t,fun _=>le_rfl⟩
  obtain ⟨p,poly⟩ : PolyCost (fun x=>b*(b+x+1)*s.eval x+t.eval x+
      (x+2*(b+1)*(x+1)*(x+1))*(2*x+2*x+1)):=by polycost
  refine ⟨p.comp (rowMajorant Z d),?_⟩
  intro n B h r m a Λ rad mr ac
  let x:=n+B+Λ+1
  let y:=(rowMajorant Z d).eval x
  obtain ⟨nx,vx,b1,mx,_⟩:=row_majorant n B Λ m Z d mr
  have ax : a≤y:=(row_majorant n B Λ a Z d ac).2.2.2.1
  have b0 : B≤y:=by change B+1≤y at b1;omega
  have log : Nat.log b n≤y:=(Nat.log_le_self b n).trans nx
  have spec:=merge n B Λ r a m (B+1) y nx b0 vx ax mx b1 rad
  have budget : outerWorkLimit b B n Λ+originalScoreWork b B n Λ (B+1) m≤t.eval y:=by omega
  have circuit:=search n Λ r a y nx vx rad ax
  have all : b*(b+Nat.log b n+1)*run n Λ r a ≤b*(b+y+1)*s.eval y:=by gcongr
  have traffic : (m+2*(b+1)*(n+1)*(m+1))*(2*Λ+2*B+1)≤(y+2*(b+1)*(y+1)*(y+1))*(2*y+2*y+1):=by gcongr
  rw [Polynomial.eval_comp]
  apply le_trans _ (poly y)
  dsimp only
  omega

end MatchingPTAS.WeightBlocks
