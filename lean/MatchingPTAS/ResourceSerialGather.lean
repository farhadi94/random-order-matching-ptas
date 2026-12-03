import MatchingPTAS.ResourceSerialTuple
import MatchingPTAS.ResourceSerialPhysical

namespace MatchingPTAS.Resources.Serial

def readCell {A : Type} {w : ℕ} (index : Word w) : List A→ℕ→ℕ→WithGates (Option A)
  | [],_,spent=>⟨none,spent⟩
  | x::xs,pos,spent=>let key:=equal index (fromNat w pos)
                     if key.result then ⟨some x,spent+key.gates⟩ else readCell index xs (pos+1) (spent+key.gates)

theorem read_cell {A : Type} {w : ℕ} (index : Word w) (xs : List A) (pos spent : ℕ)
    (i : Fin xs.length) (addr : val index=pos+i.val) (safe : pos+xs.length≤2^w) :
    (readCell index xs pos spent).result=some (xs.get i) ∧
    (readCell index xs pos spent).gates≤spent+xs.length*(3*w) := by
  induction xs generalizing pos spent with
  | nil=>exact i.elim0
  | cons x xs ih=>
    have p : pos<2^w:=by rw [List.length_cons] at safe;omega
    obtain ⟨eq,g⟩:=equal_spec index (fromNat w pos)
    rw [addr,fromNat_val _ _ p] at eq
    obtain ⟨iv,hi⟩:=i
    cases iv with
    | zero=>
      have test:=eq.2 (by simp)
      simp only [readCell,test,if_true,g,List.length_cons];constructor
      · rfl
      · exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
    | succ off=>
      have test : (equal index (fromNat w pos)).result=false:=Bool.eq_false_iff.mpr (fun yes=>by
        have:=eq.1 yes;simp at this)
      have ok : off<xs.length:=by simpa using hi
      obtain ⟨it,c⟩:=ih (pos+1) (spent+(equal index (fromNat w pos)).gates) ⟨off,ok⟩ (by change val index=pos+1+off;change val index=pos+(off+1) at addr;omega)
        (by rw [List.length_cons] at safe;omega)
      simp only [readCell,test,Bool.false_eq_true,↓reduceIte]
      refine ⟨it,c.trans ?_⟩
      rw [g,List.length_cons];apply le_of_eq;ring

def gather {n j w} (es : List (Edge n)) (digits : Fin j→Word w) :=
  let query:=fun i=>readCell (digits i) es 0 0
  (((List.finRange j).filterMap (fun i=>(query i).result)).toFinset,∑i,(query i).gates)

theorem gather_set {n j w} (es : List (Edge n)) (digits : Fin j→Word w) (target : Fin j→Fin es.length)
    (valid : ∀i,val (digits i)=(target i).val) (size : es.length≤2^w) :
    (gather es digits).1=(tupleSet target).image es.get ∧
    (gather es digits).2≤j*(es.length*(3*w)) := by
  let get:=fun i=>readCell (digits i) es 0 0
  have one (i : Fin j) : (get i).result=some (es.get (target i)) ∧ (get i).gates≤es.length*(3*w):=by
    simpa [get] using read_cell (digits i) es 0 0 (target i) (by simpa using valid i) (by simpa using size)
  constructor
  · ext e;simp only [gather,List.mem_toFinset,List.mem_filterMap,tupleSet,Finset.mem_image,Finset.mem_univ,true_and]
    simp only [List.mem_finRange,true_and]
    constructor
    · rintro ⟨i,eq⟩;exact ⟨target i,⟨i,rfl⟩,Option.some.inj ((one i).1.symm.trans eq)⟩
    · rintro ⟨_,⟨i,rfl⟩,eq⟩;exact ⟨i,(one i).1.trans (congrArg some eq)⟩
  · change (∑i,(get i).gates)≤_
    calc
      _≤∑ _i : Fin j,es.length*(3*w):=Finset.sum_le_sum (fun i _=>(one i).2)
      _=_:=by simp

end MatchingPTAS.Resources.Serial
