import MatchingPTAS.ResourceSerialOriginalScratch
import MatchingPTAS.ResourceSerialPaidTerm
import MatchingPTAS.ResourceSerialPolynomials

namespace MatchingPTAS.Resources.Serial
open QFormula

/-- At a tuple suspension point it suffices to charge the whole tuple
circuit, with the old-row filter charged for a single outstanding call.
This also pays the output digit of every lookup and every intermediate
word of the scaling and coefficient calculations. -/
def positionExtra (D l w : ℕ) :=
  D*(w*(6*(w+1)))+(D*D)*(6*w+1)+tableSize D*formulaGate ((l+1)*tableSize D+1)+
  2^tripleWidth ((l+1)*tableSize D+1)*(4*(w+1))+D*(w*(10*(w+w)))

theorem position_split (cap D l fee w : ℕ) :
    positionGates cap D l fee w D=positionExtra D l w+2^D*fee+D*(cap*(3*w)) := by
  unfold positionGates termGates positionExtra;ring

theorem tuple_headroom (D l V B Y C : ℕ) :
    ∃P : Polynomial ℕ,∀n cap Λ J,0<n→cap≤V*n→J≤C*n*(Λ+1)^2→
      positionGates cap D l J (Y*(Λ+1)) D+lookupBudget D Λ+
      (cap+1)*(2*B+1)≤n*P.eval Λ:=by
  let f:=fun x=>positionExtra D l (Y*(x+1))+2^D*(C*(x+1)^2)+D*(V*(3*(Y*(x+1))))+
                  lookupBudget D x+(V+1)*(2*B+1)
  have poly:PolyCost f:=by
    change PolyCost (fun x=>positionExtra D l (Y*(x+1))+2^D*(C*(x+1)^2)+D*(V*(3*(Y*(x+1))))+
      lookupBudget D x+(V+1)*(2*B+1))
    simp only [positionExtra,lookupBudget];polycost
  obtain ⟨P,fp⟩:=poly
  refine ⟨P,?_⟩;intro n cap Λ J pn memory job
  let w:=Y*(Λ+1)
  have once (z : ℕ):z≤n*z:=Nat.le_mul_of_pos_left z pn
  have e:=once (positionExtra D l w)
  have look:=once (lookupBudget D Λ)
  have pay:=Nat.mul_le_mul_left (2^D) job
  have scan:=Nat.mul_le_mul_left D (Nat.mul_le_mul_right (3*w) memory)
  have mem:=Nat.mul_le_mul_right (2*B+1) (Nat.add_le_add memory pn)
  apply le_trans _ (Nat.mul_le_mul_left n (fp Λ))
  rw [position_split]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e pay) scan) look) mem).trans_eq (by dsimp[f,w];ring)

end MatchingPTAS.Resources.Serial
