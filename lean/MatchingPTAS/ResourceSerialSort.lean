import MatchingPTAS.ResourceSerialROM
import MatchingPTAS.ResourceSerialPower
import MatchingPTAS.ResourceSerialView
import MatchingPTAS.ResourceLocalOpt
import Mathlib.Data.List.Sort

namespace MatchingPTAS.Resources.Serial

def rankEdge {n} (e : Edge n) : Fin (n*n) := finProdFinEquiv (e.lo,e.hi)

private theorem scalar_order (b x y p q : ℕ) (hx:x<b) (hy:y<b) :
    x+b*p≤y+b*q ↔ p<q ∨ p=q ∧ x≤y := by
  rcases lt_trichotomy p q with small|rfl|large
  · have up:=Nat.mul_le_mul_left b (Nat.succ_le_of_lt small)
    rw [Nat.mul_succ] at up
    exact (iff_of_true (by omega) (Or.inl small))
  · simp
  · have up:=Nat.mul_le_mul_left b (Nat.succ_le_of_lt large)
    rw [Nat.mul_succ] at up
    exact iff_of_false (by omega) (by omega)

def orderWord {n a} (ids : n≤2^a) (e : Edge n) := join (vertexKey ids e.hi) (vertexKey ids e.lo)

def orderTest {n a} (ids : n≤2^a) (e f : Edge n) : WithGates Bool :=
  let r:=difference (orderWord ids f) (orderWord ids e)
  ⟨r.result.2,r.gates⟩

theorem order_test {n a} (ids : n≤2^a) (e f : Edge n) :
    (orderTest ids e f).result=decide (rankEdge e≤rankEdge f) ∧ (orderTest ids e f).gates=6*(a+a) := by
  have asNum (g : Edge n) : val (orderWord ids g)=g.hi.val+2^a*g.lo.val:=by
    simp only [orderWord,join_val,vertexKey,fromNat_val _ _ (g.hi.isLt.trans_le ids),fromNat_val _ _ (g.lo.isLt.trans_le ids)]
  have rel : val (orderWord ids e)≤val (orderWord ids f) ↔ rankEdge e≤rankEdge f:=by
    rw [asNum,asNum,scalar_order _ _ _ _ _ (e.hi.isLt.trans_le ids) (f.hi.isLt.trans_le ids)]
    have eq:=scalar_order n e.hi.val f.hi.val e.lo.val f.lo.val e.hi.isLt f.hi.isLt
    exact eq.symm
  obtain ⟨good,_,count⟩:=difference_spec (orderWord ids f) (orderWord ids e)
  exact ⟨Bool.eq_iff_iff.mpr (good.trans (rel.trans (by simp))),count⟩

def insertEdge {n a} (ids : n≤2^a) (e : Edge n) : List (Edge n)→WithGates (List (Edge n))
  | []=>⟨[e],0⟩
  | f::fs=>let t:=orderTest ids e f
           if t.result then ⟨e::f::fs,t.gates⟩ else
             let q:=insertEdge ids e fs;⟨f::q.result,t.gates+q.gates⟩

theorem insert_edge {n a} (ids : n≤2^a) (e : Edge n) (xs : List (Edge n)) :
    (insertEdge ids e xs).result=xs.orderedInsert (fun p q=>rankEdge p≤rankEdge q) e ∧
    (insertEdge ids e xs).gates≤xs.length*(6*(a+a)) := by
  induction xs with
  | nil=>simp [insertEdge]
  | cons f fs ih=>
    obtain ⟨ev,g⟩:=order_test ids e f
    by_cases h:rankEdge e≤rankEdge f
    · simp [insertEdge,ev,g,h,List.orderedInsert,Nat.succ_mul]
    · have no : (orderTest ids e f).result=false:= by simp [ev,h]
      simp only [insertEdge,no,Bool.false_eq_true,↓reduceIte,List.orderedInsert_cons,if_neg h,ih.1,g,List.length_cons]
      constructor
      · trivial
      · rw [show (fs.length+1)*(6*(a+a))=fs.length*(6*(a+a))+(6*(a+a)) by ring];have t:=ih.2;omega

def orderRows {n a} (ids : n≤2^a) : List (Edge n)→WithGates (List (Edge n))
  | []=>⟨[],0⟩
  | x::xs=>let prior:=orderRows ids xs;let next:=insertEdge ids x prior.result
           ⟨next.result,prior.gates+next.gates⟩

theorem order_rows {n a} (ids : n≤2^a) (xs : List (Edge n)) :
    (orderRows ids xs).result=xs.insertionSort (fun p q=>rankEdge p≤rankEdge q) ∧
    (orderRows ids xs).gates≤xs.length^2*(6*(a+a)) := by
  induction xs with
  | nil=>simp [orderRows,List.insertionSort]
  | cons f fs ih=>
    let old:=orderRows ids fs
    obtain ⟨val,c⟩:=insert_edge ids f old.result
    have len : old.result.length=fs.length:=by rw [show old.result=_ from ih.1];simp
    constructor
    · change (insertEdge ids f old.result).result=_
      rw [val,show old.result=_ from ih.1];rfl
    · change old.gates+(insertEdge ids f old.result).gates≤_
      rw [len] at c
      have a0:=Nat.add_le_add ih.2 c
      apply a0.trans;rw [List.length_cons]
      exact (by nlinarith only [Nat.zero_le (6*(a+a)),Nat.zero_le (fs.length*(6*(a+a))) ])

/-- The order agrees with the tie break used in every local and EOF search. -/
theorem edge_rows {n a} (ids : n≤2^a) (xs : List (Edge n)) (nd:xs.Nodup) :
    (orderRows ids xs).result=edgeArray xs.toFinset := by
  letI ord : LinearOrder (Edge n):=LinearOrder.lift' (rankEdge (n:=n)) (by
    intro e f h;have both:=finProdFinEquiv.injective h
    exact Edge.ext (congrArg Prod.fst both) (congrArg Prod.snd both))
  let sorted:=xs.insertionSort (fun p q=>rankEdge p≤rankEdge q)
  have perm: sorted.Perm xs:=List.perm_insertionSort _ _
  have phy:sorted.toFinset=xs.toFinset:=by ext e;simpa using perm.mem_iff (a:=e)
  have isOrder : sorted.Pairwise (·≤·):=List.pairwise_insertionSort (r:=(·≤·)) xs
  have fixed:= (List.toFinset_sort (r:=(·≤·)) (perm.nodup_iff.mpr nd)).mpr isOrder
  rw [phy] at fixed
  exact (order_rows ids xs).1.trans fixed.symm

end MatchingPTAS.Resources.Serial
