import MatchingPTAS.ResourceSerialCoins
import MatchingPTAS.ResourceFrozenRules

/-! # Bounded bit comparisons for the actual archive lookup operations
The same linear scan finds an input weight for decoding and reads an earlier
archive membership bit. Both compare only the stored wire representation. -/
namespace MatchingPTAS.Resources.Serial

def equal : {w : ℕ} → Word w → Word w → WithGates Bool
  | _, .nil,.nil=>⟨true,0⟩
  | _, .bit x xs,.bit y ys=>
    let d:=gXor x y
    let same:=gNot d.result
    let s:=equal xs ys
    let all:=gAnd same.result s.result
    ⟨all.result,d.gates+same.gates+s.gates+all.gates⟩

theorem equal_spec {w : ℕ} (x y : Word w) :
    ((equal x y).result=true ↔ val x=val y) ∧ (equal x y).gates=3*w := by
  induction x with
  | nil=>cases y;decide
  | @bit n a as ih=>cases y with | bit b bs=>
    obtain ⟨iff,cost⟩:=ih bs
    cases a <;> cases b <;> simp [equal,gAnd,gNot,gXor,val,bit,iff,cost] <;> omega

/-- Tail recursion counts exactly the gates along the actual early exit. -/
def find (query : Word w) (key : A→Word w) : List A→ℕ→WithGates (Option A)
  | [],spent=>⟨none,spent⟩
  | a::s,spent=>
    let eq:=equal (key a) query
    if eq.result then ⟨some a,spent+eq.gates⟩ else find query key s (spent+eq.gates)

theorem find_spec {A : Type} {w} (query : Word w) (key : A→Word w) (s : List A) (spent : ℕ) :
    (find query key s spent).result=s.find? (fun a=>decide (val (key a)=val query)) ∧
    (find query key s spent).gates≤spent+s.length*(3*w) := by
  induction s generalizing spent with
  | nil=>simp [find]
  | cons a s ih=>
    obtain ⟨cp,size⟩:=equal_spec (key a) query
    by_cases cond : val (key a)=val query
    · simp [find,List.find?_cons,cp.2 cond,cond,size,Nat.succ_mul]
    · have bit0 : (equal (key a) query).result=false:=by
        cases h:(equal (key a) query).result;rfl;exact (cond (cp.1 h)).elim
      obtain ⟨v,c⟩:=ih (spent+(equal (key a) query).gates)
      simp only [find,List.find?_cons,cond,bit0,decide_false,Bool.false_eq_true,↓reduceIte,v,true_and]
      rw [size] at c ⊢
      exact c.trans_eq (by rw [List.length_cons];ring)

def edgeCode {n v : ℕ} (ids : n≤2^v) (e : Edge n) : Fin (2^(v+v)) :=
  pack₂ ⟨e.lo.val,e.lo.isLt.trans_le ids⟩ ⟨e.hi.val,e.hi.isLt.trans_le ids⟩

theorem edgeCode_inj {n v : ℕ} (ids : n≤2^v) : Function.Injective (edgeCode ids) := by
  intro a b eq
  obtain ⟨lo,hi⟩:=pack₂_inj eq
  exact Edge.ext (Fin.ext (congrArg (fun z : Fin (2^v)=>z.val) lo)) (Fin.ext (congrArg (fun z : Fin (2^v)=>z.val) hi))

/-- An actual read of the retained edge's weight, compared with at most
six endpoint-ID gates per bit per stored row. The returned weight is copied. -/
theorem stored_weight {n k cap v : ℕ} (ids : n≤2^v) (bank : Bank n k cap)
    (units : Record n→ℕ) (e : Edge n) :
    let key:=fun u : Edge n=>fromNat (v+v) (edgeCode ids u).val
    let scan:=find (key e) (fun r : Record n=>key r.edge) (retained bank) 0
    ((scan.result.map units).getD 0=retainedWeight bank units e) ∧
    scan.gates≤k*cap*(6*v) := by
  intro key scan
  have valEq (u : Edge n) : val (key u)=(edgeCode ids u).val:=fromNat_val _ _ (edgeCode ids u).isLt
  have cond (a : Record n) : decide (val (key a.edge)=val (key e))=decide (a.edge=e) := by
    rw [valEq,valEq];congr 1;exact propext ⟨fun h=>edgeCode_inj ids (Fin.ext h),fun h=>by rw [h]⟩
  obtain ⟨answer,bits⟩:=find_spec (key e) (fun r : Record n=>key r.edge) (retained bank) 0
  change scan.result=_ at answer
  simp_rw [cond] at answer
  have len : (retained bank).length≤k*cap := by
    have col (xs : List (Fin k)) : (xs.flatMap (fun j=>(bank j).rows)).length≤xs.length*cap := by
      induction xs with
      | nil=>simp
      | cons j tail ih=>
        have one:=(bank j).rows_le
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul];omega
    simpa [retained] using col (List.finRange k)
  constructor
  · rw [answer];unfold retainedWeight;cases (retained bank).find? (fun r=>decide (r.edge=e)) <;> rfl
  · calc
      scan.gates≤(retained bank).length*(3*(v+v)):=by simpa using bits
      _≤k*cap*(6*v):=by rw [show 3*(v+v)=6*v by omega];exact Nat.mul_le_mul_right _ len

end MatchingPTAS.Resources.Serial
