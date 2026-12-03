import MatchingPTAS.ResourceSerialCommonGrid
import MatchingPTAS.ResourceSerialNormalize

namespace MatchingPTAS.Resources.Serial

/-- Convert the public raw degree cutoff to the close-stage integer on the
frame's common grid. Only one long division is used, after the two products. -/
def degreeCut {u d r} (out : ℕ) (grid : Word d) (degreeN degreeD : Word u) (rate : Word r) :=
  let n:=multiply degreeN grid
  let z:=multiply degreeD rate
  let den:=Word.bit false z.result
  let val:=divide den n.result
  WithGates.mk (resizeWord out val.result.1) (n.gates+z.gates+val.gates)

theorem degree_cut {u d r} (out : ℕ) (grid : Word d) (nt dt : Word u) (rate : Word r)
    (pd:0<val dt) (pr:0<val rate) (lim : ℚ)
    (target:lim=(1/(val rate:ℚ))*((val nt:ℚ)/(val dt:ℚ))/2)
    (fit:(⌊(val grid:ℚ)*lim⌋).natAbs<2^out) :
    let z:=degreeCut out grid nt dt rate
    (val z.result:ℤ)=⌊(val grid:ℚ)*lim⌋ ∧
    z.gates≤d*(10*(u+d))+r*(10*(u+r))+(u+d)*(6*(u+r+1+1)) := by
  let n:=multiply nt grid
  let z:=multiply dt rate
  let b:=Word.bit false z.result
  obtain ⟨ntv,nc⟩:=long_product nt grid
  obtain ⟨dtv,dc⟩:=long_product dt rate
  change val n.result=_ at ntv;change val z.result=_ at dtv
  have bval:val b=2*(val dt*val rate):=by simp [b,val,bit,dtv]
  have pos:0<val b:=by rw [bval];positivity
  have divv:=quotient_value b n.result pos
  have rational:(val grid:ℚ)*lim=(val n.result:ℚ)/(val b:ℚ):=by
    rw [target,ntv,bval];push_cast;ring
  have integer:⌊(val grid:ℚ)*lim⌋=((val (divide b n.result).result.1:ℕ):ℤ):=by
    rw [rational,divv,Rat.floor_natCast_div_natCast,Int.natCast_ediv]
  have room : val (divide b n.result).result.1<2^out:=by simpa [integer] using fit
  refine ⟨?_,?_⟩
  · change ((val (resizeWord out (divide b n.result).result.1):ℕ):ℤ)=_
    rw [resize_word _ _ room,integer]
  · change n.gates+z.gates+(divide b n.result).gates≤_
    exact Nat.add_le_add (Nat.add_le_add nc dc) (divide_spec b pos n.result).2.2.le

end MatchingPTAS.Resources.Serial
