import MatchingPTAS.ResourceSerialReadView
import MatchingPTAS.ResourceSerialPhysical
import MatchingPTAS.ResourceTraceBudget
import MatchingPTAS.ResourceKnownController

/-! # Whole-pass accounting of concrete bit work on actual training arrays
A root is evaluated only when a candidates command opens a live reference
slot of its own group. The census below uses exactly these snapshots and
scans. The table-file and predicate subroutines have separate work ledgers. -/
namespace MatchingPTAS.Resources.Serial
open LocalPatterns
variable {n k cap b v : ℕ}

def scoredRoot (ids : n≤2^v) (rows : List (Record n)) (origin : Fin n)
    (rad D K C t w : ℕ) (pol : ℕ→ℚ) (answer : Finset (Edge n)→Bool) :=
  let sample:=(rows.map Record.edge).dedup
  let near:=rootRows ids sample origin rad
  let coefficient:=tableCoeff pol (fun S=>if answer S then 1 else 0) K
  let run:=fun j=>scanDigits j w (fun s=>numerator 1 t D j (encoded C (coefficient (s.image near.result.get))))
  (∑j∈Finset.range (D+1),signed (run j).result,near.gates+∑j∈Finset.range (D+1),(run j).gates)

def trainingCost (n cap v R D w : ℕ) :=
  R*(cap*(4*(n*(3*v))+1))+cap*(2*(n*(3*v))+1)+(D+1)*(cap+1)^D*(5*w)

theorem scored_root (P : Polynomial ℚ) (K C : ℕ) :
    ∃A : ℕ,∀ {n cap v : ℕ} (ids : n≤2^v) (rows : List (Record n)) (origin : Fin n)
      (radius D t w : ℕ) (pol : ℕ→ℚ) (answer : Finset (Edge n)→Bool)
      (tab : ∀j≤D,pol j=P.eval (j:ℚ)) (_pt : 1≤t) (_cap : rows.length≤cap)
      (_fits : (cap+1)^D*(A*t^D)<2^w),
      let near:=readView (rows.map Record.edge).dedup origin radius
      let coefficient:=tableCoeff pol (fun S=>if answer S then 1 else 0) K
      let job:=scoredRoot ids rows origin radius D K C t w pol answer
      job.1=stageCounter near.get coefficient D C 1 t ∧
      job.2≤trainingCost n cap v radius D w := by
  obtain ⟨A,h⟩:=physical_cursor_all P K C
  refine ⟨A,?_⟩
  intro n cap v ids rows origin radius D t w pol answer tab pt capFit fit near coeff job
  let sample:=(rows.map Record.edge).dedup
  let nearRun:=rootRows ids sample origin radius
  obtain ⟨eq,work,len⟩:=root_rows ids sample origin radius
  have small : sample.length≤cap:=by
    apply LE.le.trans _ capFit;simpa [sample] using (List.dedup_sublist (rows.map Record.edge)).length_le
  have localLen : nearRun.result.length≤cap:=len.trans small
  have f : (nearRun.result.length+1)^D*(A*t^D)<2^w := lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right localLen 1) D)) fit
  obtain ⟨values,gates⟩:=h pol answer tab nearRun.result.get pt f
  constructor
  · change _=stageCounter near.get _ _ _ _ _
    change nearRun.result=near at eq
    rw [←eq];exact values
  · have vg : nearRun.gates≤radius*(cap*(4*(n*(3*v))+1))+cap*(2*(n*(3*v))+1):=work.trans (by gcongr)
    apply (Nat.add_le_add vg gates).trans
    unfold trainingCost;gcongr

def boundaryBill (code : CopyCode n k cap b) (s : Frame n k cap b)
    (amount : Fin k→ℕ→List (Record n)→Fin n→ℕ) : Window k→ℕ
  | .candidates g i=>∑j : Fin k,if code.group j=g then
      match s.scratch[j.val] with
      | .reference _ (.live rows _) => ∑u : Fin n,amount j i rows u
      | _=>0
    else 0
  | _=>0

theorem boundary_bill (code : CopyCode n k cap b) (s : Frame n k cap b)
    (amount : Fin k→ℕ→List (Record n)→Fin n→ℕ) (H : ℕ)
    (bound : ∀j i xs u,xs.length≤cap → amount j i xs u≤H) (op : Window k) :
    boundaryBill code s amount op≤k*(n*H) := by
  cases op with
  | candidates g i=>
    unfold boundaryBill
    calc
      _≤∑ _j : Fin k,n*H:=by
        apply Finset.sum_le_sum;intro j _;split
        · cases s.scratch[j.val] with
          | reference st marks=>cases marks with
            | stopped=>simp
            | live rows fit=>exact (Finset.sum_le_sum (s:=Finset.univ) (fun u _=>bound j i rows u fit)).trans_eq (by simp)
          | _=>simp
        · simp
      _=_:=by simp
  | _=>simp [boundaryBill]

def billOp (code : CopyCode n k cap b) (s : Frame n k cap b)
    (cost : Fin k→ℕ→List (Record n)→Fin n→ℕ) : Op (Window k) (Record n)→ℕ
  | .arrival ..=>0
  | .boundary w=>boundaryBill code s cost w

/-- All physically evaluated root charges are included even when different
roots have distinct reference views, registers, prices and callbacks. -/
theorem chronological_bill (code : CopyCode n k cap b) (ss : List (Window k×ℕ)) (xs : List (Record n))
    (state : ℕ→Frame n k cap b) (cost : ℕ→Fin k→ℕ→List (Record n)→Fin n→ℕ)
    (H : ℕ) (uniform : ∀z j i rs u,rs.length≤cap→cost z j i rs u≤H) :
    (((blockTrace ss xs).zipIdx).map (fun p=>billOp code (state p.2) (cost p.2) p.1)).sum≤ss.length*(k*(n*H)) := by
  let B:=k*(n*H)
  have aux (ops : List (Op (Window k) (Record n))) (z : ℕ) :
      ((ops.zipIdx z).map (fun p=>billOp code (state p.2) (cost p.2) p.1)).sum≤(ops.map (Op.cost 0 B)).sum := by
    induction ops generalizing z with
    | nil=>simp
    | cons op ops ih=>
      have one : billOp code (state z) (cost z) op≤op.cost 0 B:=by
        cases op with
        | boundary w=>exact boundary_bill code _ _ H (uniform z) w
        | arrival=>rfl
      simp only [List.zipIdx_cons,List.map_cons,List.sum_cons];exact Nat.add_le_add one (ih _)
  simpa only [trace_cost,Nat.mul_zero,Nat.zero_add,B] using aux (blockTrace ss xs) 0

end MatchingPTAS.Resources.Serial
