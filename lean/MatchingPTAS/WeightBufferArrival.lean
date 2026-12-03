import MatchingPTAS.WeightHorizonDispatch
import MatchingPTAS.SmallRankController
import MatchingPTAS.ResourceBankStorage

/-! The exact-input fallback appends a record by writing the next free
slot. The list stored here is in reverse arrival order; one reverse scan
recovers the prefix passed to the matching decoder. -/
namespace MatchingPTAS.UnknownLength
open Resources Resources.Serial

structure BufferRegisters (n w : ℕ) where
  count : Word w
  rows : List (Record n)

def receive {n w : ℕ} (limit : Word w) (rowWidth : ℕ) (s : WithGates (BufferRegisters n w)) (x : Record n) :=
  let add:=below s.result.count limit
  let next:=countNext s.result.count
  let rows:=if add.result then x::s.result.rows else s.result.rows
  let copied:=if add.result then rowWidth else 0
  (⟨⟨next.result.1,rows⟩,s.gates+add.gates+next.gates+copied⟩ : WithGates (BufferRegisters n w))

def readBuffer {n w : ℕ} (limit : Word w) (rowWidth : ℕ) (xs : List (Record n)) :=
  xs.foldl (receive limit rowWidth) ⟨⟨zero w,[]⟩,0⟩

theorem read_buffer {n w : ℕ} (limit : Word w) (rowWidth : ℕ) (xs : List (Record n))
    (fit : xs.length<2^w) :
    let q:=readBuffer limit rowWidth xs
    val q.result.count=xs.length ∧ q.result.rows.reverse=xs.take (val limit) ∧
      q.gates≤xs.length*(11*w+1+rowWidth) := by
  induction xs using List.reverseRecOn with
  | nil=>simp [readBuffer]
  | append_singleton xs x ih=>
    let s:=readBuffer limit rowWidth xs
    have cap:xs.length+1<2^w:=by simpa using fit
    obtain ⟨count,buf,bill⟩:=ih (by omega)
    change val s.result.count=xs.length at count
    have c:=count_next s.result.count (by omega)
    have pending:=below_spec s.result.count limit
    have test : (below s.result.count limit).result=decide (xs.length<val limit):=by rw [pending.1,count]
    have rwLast : readBuffer limit rowWidth (xs++[x])=receive limit rowWidth s x := by
      simp [readBuffer,s,List.foldl_append]
    rw [rwLast]
    refine ⟨?_,?_,?_⟩
    · simpa only [receive,c.1,count,List.length_append,List.length_singleton]
    · have next:=buffer_prefix (val limit) xs x
      by_cases go : xs.length<val limit
      · simpa only [receive,test,decide_eq_true go,if_true,List.reverse_cons,show s.result.rows.reverse=_ from buf,
          bufferNext,if_pos go] using next
      · simpa only [receive,test,decide_eq_false go,Bool.false_eq_true,if_false,show s.result.rows.reverse=_ from buf,
          bufferNext,if_neg go] using next
    · change s.gates+(below s.result.count limit).gates+(countNext s.result.count).gates+
        (if (below s.result.count limit).result then rowWidth else 0)≤_
      rw [pending.2,c.2,List.length_append,List.length_singleton,Nat.succ_mul xs.length (11*w+1+rowWidth)]
      change s.gates≤_ at bill
      split <;> omega

theorem buffer_register_bits {n w B v : ℕ} (ids : n≤2^v) (limit : Word w) (xs : List (Record n))
    (fit : xs.length<2^w) (data : ∀x∈xs,recordBound B x) :
    let R:=(v+v)+(B+B)
    let q:=readBuffer limit R xs
    (∃a : List (SmallRecord n B),a.map Subtype.val=q.result.rows ∧
      ((a.map (packRecord ids)).length)*R≤(val limit)*R) ∧
      w+(q.result.rows.length+1)*R+5*w+3≤6*w+((val limit)+1)*R+3 := by
  intro R q
  obtain ⟨_,shape,_⟩:=read_buffer limit R xs fit
  have rows : q.result.rows=(xs.take (val limit)).reverse := by
    simpa only [List.reverse_reverse] using (congrArg List.reverse shape)
  have cap : q.result.rows.length≤val limit := by rw [rows,List.length_reverse,List.length_take];exact Nat.min_le_left ..
  have good (y : Record n) (mem : y∈q.result.rows) : recordBound B y := by
    rw [rows,List.mem_reverse] at mem
    exact data y ((List.take_sublist _ _).subset mem)
  let a : List (SmallRecord n B) := q.result.rows.attachWith (recordBound B) good
  have den : a.map Subtype.val=q.result.rows := List.attachWith_map_subtype_val good
  have len : a.length=q.result.rows.length := List.length_attachWith
  refine ⟨⟨a,den,by rw [List.length_map,len];exact Nat.mul_le_mul_right _ cap⟩,?_⟩
  have h : (q.result.rows.length+1)*R ≤ (val limit+1)*R := Nat.mul_le_mul_right R (by omega)
  change w+(q.result.rows.length+1)*R+5*w+3≤6*w+(val limit+1)*R+3
  omega

end MatchingPTAS.UnknownLength
