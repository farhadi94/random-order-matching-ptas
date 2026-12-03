import MatchingPTAS.WeightBufferArrival
import MatchingPTAS.WeightSerialBuffer

/-! The buffer-register interpreter supplies exactly the rows read by
either EOF fallback. This includes a length guess retired before its
horizon, should its stored prefix be inspected. -/
namespace MatchingPTAS.WeightBlocks
open UnknownLength Resources Resources.Serial CausalCall

theorem fitting_buffer_frame {n w : ℕ} (limit : Word w) (R L W : ℕ)
    (xs : List (Record n)) (room : xs.length<2^w) (small : xs.length≤val limit) :
    let A:=bufferedBranch n (val limit) L W
    let physical:=readBuffer limit R xs
    ∀s∈(A.core.read A.core.start xs).support,
      s.buf=physical.result.rows.reverse ∧
      A.finish s=PMF.pure (bufferRecords L W physical.result.rows.reverse) := by
  intro A physical s live
  have valid : s.count=xs.length ∧ s.buf=xs.take (val limit):=bank_shape _ _ _ xs s live
  have same : s.buf=physical.result.rows.reverse := valid.2.trans (read_buffer limit R xs room).2.1.symm
  refine ⟨same,?_⟩
  change (if s.count≤val limit then PMF.pure (bufferRecords L W s.buf) else _) = _
  rw [if_pos (valid.1 ▸ small),same]

theorem fitting_buffer_decode {n v w : ℕ} (ids : n≤2^v) (limit : Word w) (R W L u : ℕ)
    (G : GraphInput n) (integer : IntegerInput G W) (xs : List (Record n))
    (original : ∀y∈xs,y∈G.records) (small : xs.length≤val limit) (room : xs.length<2^w)
    (price : L^2*W<2^u) :
    let physical:=readBuffer limit R xs
    let data:=physical.result.rows.reverse
    let out:=solveArchive ids (bufferBank data) inputUnits u L (edgeSet data.toFinset) (W*n) ∅ 0
    out.result=bufferAnswer L W xs ∧
      physical.gates+out.gates≤xs.length*(11*w+1+R)+
      W*n*(((n+1)^L+1)*probeGates n 1 xs.length v u L xs.length) := by
  intro physical data out
  have eq : data=xs := (read_buffer limit R xs room).2.1.trans (List.take_of_length_le small)
  obtain ⟨same,bound⟩:=buffer_circuit ids G W L u integer data (fun y hy=>original y (eq ▸ hy)) price
  rw [eq] at same bound
  have replace : out=solveArchive ids (bufferBank xs) inputUnits u L (edgeSet xs.toFinset) (W*n) ∅ 0 := by
    dsimp only [out]
    rw [eq]
  rw [replace]
  exact ⟨same,Nat.add_le_add (read_buffer limit R xs room).2.2 bound⟩

end MatchingPTAS.WeightBlocks
