import MatchingPTAS.ResourceSerialCommonGrid
import MatchingPTAS.ResourceSerialReductionRegisters
import MatchingPTAS.WeightRouterPowerSchedule

namespace MatchingPTAS.Resources.Serial
open WeightBlocks

def registerGrid {w q p} (out : ℕ) (z : Bool×Word w) (num den : Word q) (grid : Word p) :=
  let a:=multiply z.2 num
  let m:=multiply a.result grid
  let qr:=registerDivide den m.result
  WithGates.mk (z.1,resizeWord out qr.result.1) (a.gates+m.gates+qr.gates)

theorem register_grid {w q p} (out : ℕ) (z : Bool×Word w) (num den : Word q) (grid : Word p) :
    registerGrid out z num den grid=commonGrid out z num den grid:=by
  simp only [registerGrid,commonGrid,register_divide]

/-- During the division all original scalar arguments and the first
intermediate product may still be live. Each divider digit uses the
same fixed set of registers. This remains true when numerator and
denominator share common factors. -/
theorem grid_digit_space {w q p} (out : ℕ) (z : Bool×Word w) (num den : Word q) (grid : Word p)
    (a b : List Bool) (split : highBits (multiply (multiply z.2 num).result grid).result=a++b) :
    let l:=w+q+p
    let row:=runDivide den a ⟨0,.nil,zero q⟩ 0
    (1+w+q+q+p+(w+q)+out)+(l+q+row.result.width+2*q+4*(q+1)+1)
       ≤ 12*(w+q+p+out+1) := by
  have h:=division_storage den (multiply (multiply z.2 num).result grid).result a b split
  dsimp only at h ⊢;omega

/-- A multiplication digit of the actual shift-and-add code has its
two persistent product registers, both candidates for their updates,
the immutable multiplier suffix, and a carry per ripple operation. -/
theorem product_digit_room {m n} (x : Word m) (y : Word n) (early late : List Bool)
    (part:highBits y=early++late) :
    m+n+2*(m+n)+3*(m+n)+late.length+2≤8*(m+n+1):=by
  have count:early.length+late.length=n:=by simpa only [List.length_append,high_length] using congrArg List.length part.symm
  omega

end MatchingPTAS.Resources.Serial
