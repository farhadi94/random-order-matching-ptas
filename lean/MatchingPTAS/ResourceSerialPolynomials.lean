import MatchingPTAS.ResourceSerialCallback
import MatchingPTAS.ResourceSerialRun
import MatchingPTAS.ResourceSerialPosition

/-! # Uniform polynomial certificates for the physical bit-gate ledgers
The degree cap, local iteration count, output radius and fixed arithmetic
palette can be chosen arbitrarily, once per approximation. The polynomial is
uniform in the number of vertices, the archive cap and each dynamic word width. -/
namespace MatchingPTAS.Resources.Serial
open Polynomial

def PolyCost (f : ℕ→ℕ) := ∃p : Polynomial ℕ,∀x,f x≤p.eval x

theorem PolyCost.id : PolyCost id:=⟨X,fun x=>by simp⟩
theorem PolyCost.fixed (c : ℕ) : PolyCost (fun _=>c):=⟨C c,fun x=>by simp⟩
theorem PolyCost.sum {f g} (F : PolyCost f) (G : PolyCost g) : PolyCost (fun x=>f x+g x):=by
  obtain ⟨p,fp⟩:=F; obtain ⟨q,gq⟩:=G
  exact ⟨p+q,fun x=>by simpa using Nat.add_le_add (fp x) (gq x)⟩
theorem PolyCost.times {f g} (F : PolyCost f) (G : PolyCost g) : PolyCost (fun x=>f x*g x):=by
  obtain ⟨p,fp⟩:=F; obtain ⟨q,gq⟩:=G
  exact ⟨p*q,fun x=>by simpa using Nat.mul_le_mul (fp x) (gq x)⟩
theorem PolyCost.pow {f} (F : PolyCost f) (m : ℕ) : PolyCost (fun x=>(f x)^m):=by
  obtain ⟨p,fp⟩:=F; exact ⟨p^m,fun x=>by simpa using Nat.pow_le_pow_left (fp x) m⟩

syntax "polycost" : tactic
macro_rules | `(tactic| polycost) => `(tactic|
  first | assumption | exact PolyCost.id | apply PolyCost.fixed
        | apply PolyCost.sum <;> polycost | apply PolyCost.times <;> polycost | apply PolyCost.pow <;> polycost)

theorem grid_polynomial (k u D t : ℕ) : PolyCost (fun x=>gridBudget k x x u D t) := by
  induction t with
  | zero=>exact PolyCost.fixed _
  | succ t ih=>simp only [gridBudget,termCost];polycost

theorem callback_polynomial {k b} (r : TestRecipe k b) (D u : ℕ) :
    PolyCost (fun x=>callbackGates r x x x x D u x) := by
  have grid:=grid_polynomial k u D r.iterations
  simp only [callbackGates,degreeGates,oldCost,seedEdgeCost,maskGates,freeGates]
  polycost

theorem position_polynomial {H : ℕ→ℕ} (cost : PolyCost H) (D l : ℕ) :
    PolyCost (fun x=>positionGates x D l (H x) x D) := by
  simp only [positionGates,termGates];polycost

theorem eof_polynomial (k L W u : ℕ) :
    PolyCost (fun x=>W*x*(((x+1)^L+1)*probeGates x k x x u L (2*k*x))) := by
  unfold probeGates maskGates;polycost

/-- All varying bounds may be majorized by one common x. The displayed
polynomial includes fair retry comparisons, full root circuit bills across
all slots and commands, and bounded-weight exact local EOF search. -/
def knownGateMajor {k b} (r : TestRecipe k b) (R D l u L W : ℕ) (x : ℕ) :=
  let callbacks:=callbackGates r x x x x D u x
  let roots:=x^2*(6*x)+(R*(x*(4*(x*(3*x))+1))+x*(2*(x*(3*x))+1))+
            (D+1)*((x+1)^D*(positionGates x D l callbacks x D+5*x))
  treeBudget (x*x) x k x (b*x)*(x*(2*(6*(x+1)+1)))+x*(k*(x*roots))+
     W*x*(((x+1)^L+1)*probeGates x k x x u L (2*k*x))

theorem known_gate_polynomial {k b} (r : TestRecipe k b) (R D l u L W : ℕ) :
    PolyCost (knownGateMajor r R D l u L W) := by
  have pos:=position_polynomial (callback_polynomial r D u) D l
  have eof:=eof_polynomial k L W u
  change PolyCost (fun x=>knownGateMajor r R D l u L W x)
  simp only [knownGateMajor,treeBudget];polycost

end MatchingPTAS.Resources.Serial
