import MatchingPTAS.ResourceSerialGuardedWrite

/-! A single polynomial for the deterministic administration of a completed
physical pass. Here the independent variable dominates the physical capacity,
vertex count, operand *widths*, true stage count and per-root scorer cost. -/
namespace MatchingPTAS.Resources.Serial

def controllerPoly (X : ℕ) :=
  let sealedVotes:=X*(X+2*(X*(3*X))+(10*X+6)*(X+X)+4+(2*(X*(3*X))+2*((8*X^3)*(4*X))))
  sealedVotes+commitCost X X X X X X X+boundaryWork X X X X X X X X X+22*X+6*X

theorem combined_controller_bill (n k cap v B C w S o q u score X : ℕ)
    (params : n≤X ∧ k≤X ∧ cap≤X ∧ v≤X ∧ B≤X ∧ C≤X ∧ w≤X ∧ S+1≤X ∧ o≤X ∧ q≤X ∧ u≤X ∧ score≤X) :
    voteWork n k v B C (wordBits (S+1)) o+commitCost n k v B C w q+
      boundaryWork n k cap v B u q w score+22*k+6*q≤controllerPoly X := by
  obtain ⟨hn,hk,hcap,hv,hB,hC,hw,hS,ho,hq,hu,hs⟩:=params
  have rows:=rate_table_size S
  have tab : 2^((wordBits (S+1)+wordBits (S+1))+wordBits (S+1))≤8*X^3 :=
    rows.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS 3))
  dsimp only [voteWork,controllerPoly,commitCost,boundaryWork,endpointWork,replayBill]
  gcongr

theorem controller_polynomial (X : ℕ) : controllerPoly X =
    88*X^5+23*X^4+112*X^3+97*X^2+45*X := by
  unfold controllerPoly commitCost boundaryWork endpointWork replayBill
  ring

end MatchingPTAS.Resources.Serial
