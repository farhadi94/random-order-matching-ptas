import MatchingPTAS.ResourceSerialNumericEnvelope

/-! Absorb the public upper bound on the number of retained labels into a
fixed polynomial in the vertex count, precision and confidence length. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial

noncomputable def rowMajorant (Z d : ℕ) : Polynomial ℕ :=
  Polynomial.X+1+Polynomial.C Z*Polynomial.X*Polynomial.X^d

theorem row_majorant (n B v m Z d : ℕ) (fit : m≤Z*n*v^d) :
    let x:=n+B+v+1
    let y:=(rowMajorant Z d).eval x
    n≤y ∧ v≤y ∧ B+1≤y ∧ m≤y ∧ x≤y := by
  intro x y
  have nx : n≤x:=by dsimp [x];omega
  have vx : v≤x:=by dsimp [x];omega
  have bx : B+1≤x:=by dsimp [x];omega
  have grow : m≤Z*x*x^d:=fit.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ nx) (Nat.pow_le_pow_left vx d))
  have eq : y=x+1+Z*x*x^d:=by simp [y,rowMajorant]
  omega

theorem compose_row_cost (Z d : ℕ) (p : Polynomial ℕ) :
    ∃q : Polynomial ℕ,∀n B v m count cost, m≤Z*n*v^d →
      count≤n^2 → (∀x,n≤x → v≤x → B+1≤x → m≤x → cost≤p.eval x) →
      count*cost≤q.eval (n+B+v+1) := by
  refine ⟨Polynomial.X^2*(p.comp (rowMajorant Z d)),?_⟩
  intro n B v m count cost rows length work
  let x:=n+B+v+1
  let y:=(rowMajorant Z d).eval x
  obtain ⟨nx,vx,bx,mx,_⟩:=row_majorant n B v m Z d rows
  have steps : count≤x^2:=length.trans (Nat.pow_le_pow_left (by dsimp [x];omega) 2)
  have total:=Nat.mul_le_mul steps (work y nx vx bx mx)
  simpa [x,y,Polynomial.eval_comp] using total

end MatchingPTAS.WeightBlocks
