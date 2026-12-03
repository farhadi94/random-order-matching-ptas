import MatchingPTAS.WeightSmallStep
import MatchingPTAS.WeightMeteredHorizonBank

/-! An unconditional bounded-integer reader for the small-horizon choice.
All input words fit the fixed integer bound supplied by the weight
reduction, regardless of the precision of original weights. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength

def smallReader {n w : ℕ} (cap L W R : ℕ) (limit : Word w) : ChildReader (bufferedBranch n cap L W) :=
  ⟨shortResident w R,shortOpen n cap L W w,shortAdvance limit R⟩

theorem small_reader_cost {n w b : ℕ} (cap L W v : ℕ) (limit : Word w)
    (right : val limit=cap) (clock : n*n<2^w) :
    let R:=(v+v)+(b^b+b^b)
    let A:=bufferedBranch n cap L W
    let reader:=smallReader (n:=n) cap L W R limit
    RoutedChild (b:=b) A reader.resident reader.start reader.step
      (w+(cap+1)*R) (12*w+1+(2*cap+2)*R) (6*w+3+(4*cap+3)*R) := by
  intro R A reader
  refine ⟨?_,?_,?_,?_⟩
  · change (PMF.pure _).map MeteredChild.value=_
    rw [PMF.pure_map,short_start]
  · intro z hz
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp hz
    change w≤_ ∧ w≤_ ∧ w≤_
    omega
  · intro g ints xs size good s live
    have buf:= (bank_shape _ _ _ xs s live).2
    change w+s.buf.length*R≤w+(cap+1)*R
    rw [buf,List.length_take]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.min_le_left ..).trans (Nat.le_succ cap))) _
  · intro g ints xs size good s live e valid
    obtain ⟨count,buf⟩:=bank_shape _ _ _ xs s live
    have room : s.count+1<2^w:=by rw [count];omega
    exact short_advance limit R right s e room (by rw [buf,List.length_take];exact Nat.min_le_left ..)

theorem small_reader_storage {n w b : ℕ} (cap L W v : ℕ) (limit : Word w) (right : val limit=cap)
    (ids : n≤2^v) (g : GraphInput n) (xs : List (Record n)) (room : xs.length<2^w)
    (good : ∀r∈xs,GoodLabel g (b^b) r)
    (s : (bufferedBranch n cap L W).core.State) (live : s∈((bufferedBranch n cap L W).core.read
        (bufferedBranch n cap L W).core.start xs).support) :
    let R:=(v+v)+(b^b+b^b)
    ∃a : List (SmallRecord n (b^b)),a.map Subtype.val=s.buf.reverse ∧
      (a.map (packRecord ids)).length*R≤cap*R := by
  intro R
  let q:=readBuffer limit R xs
  obtain ⟨a,h,len⟩:=(buffer_register_bits ids limit xs room (fun r hr=>(good r hr).2)).1
  have logical:=(bank_shape _ _ _ xs s live).2
  have real:=(read_buffer limit R xs room).2.1
  rw [right] at real len
  exact ⟨a,h.trans (by simpa [q] using congrArg List.reverse (real.trans logical.symm)),len⟩

end MatchingPTAS.WeightBlocks
