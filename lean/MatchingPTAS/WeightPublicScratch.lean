import MatchingPTAS.WeightSerialScoreRegisters
import MatchingPTAS.WeightRouterLiveMemory
import MatchingPTAS.WeightOfferPrecision
import MatchingPTAS.ResourceCopies

/-! Space for the active weight-router buffers and for the products in the
final matching sum, in the parameters of the streaming theorem. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial

theorem router_public_scratch {b : ℕ} (hb : 1<b) (B n h : ℕ) :
    let Λ := logBudget n h
    routingTableBits b B n + 16*arithmeticWidth b B (indexBits n)+16 ≤
      (2*(512*(b+1)^3+4*(b+1)*(b^b+1)))*Λ*(B+Λ) := by
  let Λ := logBudget n h
  let C := 512*(b+1)^3+4*(b+1)*(b^b+1)
  have small : Nat.log b n ≤ Nat.log 2 n := Nat.log_anti_left (by decide) (by omega)
  have factor : indexBits n+Nat.log b n+1 ≤ 2*Λ := by dsimp [indexBits,Λ,logBudget];omega
  have pos : 0<Λ := Nat.succ_pos _
  have bound := Nat.mul_le_mul (Nat.mul_le_mul_left C (by omega : B+1≤B+Λ)) factor
  exact (tables_and_registers b B n).trans (bound.trans_eq (by ring))

theorem decoded_register_width (b B : ℕ) :
    decodedWidth b B+1 ≤ (b^b+b*b+2*b+3)*(B+1) := by
  dsimp [decodedWidth]
  nlinarith only [Nat.zero_le (B*b^b),Nat.zero_le (B*b*b),Nat.zero_le (B*b),Nat.zero_le B]

theorem score_public_scratch {α : Type} (b B n h : ℕ) (hn : 0<n)
    (get : α→WithGates (Word (decodedWidth b B) × Word (decodedWidth b B)))
    (seen : List α) (more : seen.length<n) :
    let Λ := logBudget n h
    let x := (scanScore get seen zeroRatio 0).result
    10*(x.width+decodedWidth b B+1)+4 ≤ (10*(b^b+b*b+2*b+3)+14)*n*(B+Λ) := by
  let Λ := logBudget n h
  let C := b^b+b*b+2*b+3
  have pos : 0<Λ:=Nat.succ_pos _
  have reg : decodedWidth b B+1≤C*(B+Λ):=(decoded_register_width b B).trans
    (Nat.mul_le_mul_left _ (by omega))
  have wide := Nat.mul_le_mul_left n reg
  have tall : 1≤n*(B+Λ) := Nat.mul_pos hn (by omega)
  apply (score_run_storage get seen n more).trans
  change 10*(1+n*(decodedWidth b B+1))+4≤(10*C+14)*n*(B+Λ)
  nlinarith only [wide,tall]

end MatchingPTAS.WeightBlocks
