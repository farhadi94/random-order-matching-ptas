import MatchingPTAS.ResourceSerialRoutedChild
import MatchingPTAS.ResourceSerialStateSpace

namespace MatchingPTAS.Resources.Serial
open CausalCall WeightBlocks UnknownLength
variable {O I W : ℕ} {τ : ℚ}

structure AllocatedChild (a : ProgramRecipe O I W τ) (n cap b Λ N retry held peak guard : ℕ)
    (init : PMF (MeteredChild (ClockPC (Window a.K)×Option (Frame n a.K cap a.B))))
    (advance : (ClockPC (Window a.K)×Option (Frame n a.K cap a.B))→Record n→
        PMF (MeteredChild (ClockPC (Window a.K)×Option (Frame n a.K cap a.B)))) where
  width : ℕ
  count : ℕ
  machine : RegisterMachine a n cap width Λ
  codeUnits : machine.units=inputUnits
  frameGuardWidth : machine.guardWidth=guard
  costGrid : ℕ
  rootCost : ℕ
  model : ∀G : GraphInput n,IntegerInput G (b^b)→machine.Model (GoodLabel G (b^b)) costGrid rootCost
  agenda : ∀z∈a.schedule,machine.Command costGrid (.boundary z.1)
  horizonFits : N<2^count
  commandFits : a.schedule.length≤2^count
  registerFits : n^2*costGrid+costGrid<2^width
  administrative : ((count+count+1)+(count+count+1)*a.schedule.length+1)+
    adminSpace n a.K cap a.B Λ machine.B width machine.clockWidth machine.S (machine.rateWidth+1)≤held
  initialUses : init=machine.startCharge count retry N held peak a.schedule
  nextUses : advance=machine.childUpdate count retry held peak

/-- The live state written by the register interpreter, with arbitrary
noncanonical retained row order, has a lossless fixed-width encoding. -/
theorem AllocatedChild.encoded {a : ProgramRecipe O I W τ} {n cap b Λ N retry held peak guard : ℕ}
    {init advance} (s : AllocatedChild a n cap b Λ N retry held peak guard init advance) (U : ℕ)
    (G : GraphInput n) (ints : IntegerInput G (b^b)) :
    Nonempty ((CompactPC (a.schedule.map Prod.fst) a.schedule.length s.count ×
      {z // s.machine.valid (GoodLabel G (b^b)) s.costGrid U z}) ↪ Fin (2^held)):=by
  have space:=s.machine.heldField (GoodLabel G (b^b)) s.costGrid U s.rootCost s.count (s.model G ints)
    (a.schedule.map Prod.fst) (by simpa using s.commandFits)
  simp only [List.length_map] at space
  have includeFrame : frameShape n a.K cap a.B s.machine.B Λ s.width s.machine.clockWidth≤
      adminSpace n a.K cap a.B Λ s.machine.B s.width s.machine.clockWidth s.machine.S (s.machine.rateWidth+1):=by
    unfold adminSpace;omega
  have used:=s.administrative
  let bits:=(s.count+s.count+1)+(s.count+s.count+1)*a.schedule.length
  have usable : bits+(1+frameShape n a.K cap a.B s.machine.B Λ s.width s.machine.clockWidth)≤held:=by
    dsimp [bits];omega
  exact ⟨(Function.Embedding.mk space.put space.faithful).trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) usable))⟩

end MatchingPTAS.Resources.Serial
