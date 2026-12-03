import MatchingPTAS.ResourceSerialMerge
import MatchingPTAS.ResourceSerialWide
import MatchingPTAS.ResourceSerialGCD

namespace MatchingPTAS.Resources.Serial

/-- Rewire an existing register to a different width. High zero wires may
be discarded or appended; no arithmetic is performed. -/
def resizeWord : (out : ℕ)→{w : ℕ}→Word w→Word out
  | 0,_,_=>.nil
  | u+1,_,.nil=>.bit false (resizeWord u .nil)
  | u+1,_,.bit b xs=>.bit b (resizeWord u xs)

theorem resize_word (out : ℕ) (x : Word w) (fits : val x<2^out) : val (resizeWord out x)=val x:=by
  induction out generalizing w with
  | zero=>simp [resizeWord,val];omega
  | succ u ih=>
    cases x with
    | nil=>simp [resizeWord,val,bit,ih .nil (by simp [val,Nat.two_pow_pos])]
    | bit b xs=>
      have room : val xs<2^u:=by rw [val,pow_succ] at fits;omega
      simp [resizeWord,val,ih xs room]

def commonGrid {w q p} (out : ℕ) (z : Bool×Word w) (num den : Word q) (grid : Word p) :=
  let left:=multiply z.2 num
  let m:=multiply left.result grid
  let quo:=divide den m.result
  WithGates.mk (z.1,resizeWord out quo.result.1) (left.gates+m.gates+quo.gates)

theorem common_grid {w q p} (out : ℕ) (z : Bool×Word w) (num den : Word q) (grid : Word p)
    (hd : 0<val den) (target : ℤ)
    (exact : (target:ℚ)=(termValue z:ℚ)*(val num:ℚ)*(val grid:ℚ)/(val den:ℚ))
    (fits : target.natAbs<2^out) :
    let g:=commonGrid out z num den grid
    termValue g.result=target ∧ g.gates≤q*(10*(w+q))+p*(10*(w+q+p))+(w+q+p)*(6*(q+1)) := by
  let left:=multiply z.2 num
  let m:=multiply left.result grid
  let quo:=divide den m.result
  obtain ⟨a,ac⟩:=long_product z.2 num
  obtain ⟨b,bc⟩:=long_product left.result grid
  obtain ⟨value,rem,dc⟩:=divide_spec den hd m.result
  change val left.result=_ at a;change val m.result=_ at b
  change val quo.result.1*val den+val quo.result.2=val m.result at value
  change val quo.result.2<val den at rem
  have cross : target*(val den:ℤ)=termValue z*(val num:ℤ)*(val grid:ℤ):=by
    have e:=(eq_div_iff (by exact_mod_cast (Nat.ne_of_gt hd) : (val den:ℚ)≠0)).mp exact
    exact_mod_cast e
  have magn : target.natAbs*val den=val z.2*val num*val grid:=by
    simpa [Int.natAbs_mul,term_magnitude] using congrArg Int.natAbs cross
  have qeq : val quo.result.1=target.natAbs:=by
    have qv:=congrArg (·/val den) value
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt rem,Nat.zero_add,b,a,←magn,Nat.mul_div_cancel _ hd] at qv
    exact qv
  have final : val (resizeWord out quo.result.1)=target.natAbs:=(resize_word out _ (qeq.trans_lt fits)).trans qeq
  constructor
  · apply mul_right_cancel₀ (b:=(val den:ℤ)) (by exact_mod_cast Nat.ne_of_gt hd)
    rw [cross]
    change (if z.1 then -((val (resizeWord out quo.result.1):ℕ):ℤ) else ↑(val (resizeWord out quo.result.1)))*(val den:ℤ)=_
    rw [final]
    have nat : (target.natAbs:ℤ)*(val den:ℤ)=(val z.2:ℤ)*(val num:ℤ)*(val grid:ℤ):=by exact_mod_cast magn
    by_cases h:z.1=true
    · simp only [termValue,h,if_true,neg_mul]
      exact congrArg Neg.neg nat
    · simp only [termValue,h,if_false]
      exact nat
  · change left.gates+m.gates+quo.gates≤_
    exact Nat.add_le_add (Nat.add_le_add ac bc) dc.le

end MatchingPTAS.Resources.Serial
