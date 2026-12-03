import MatchingPTAS.ResourceSerialRegion

namespace MatchingPTAS.Resources.Serial

def markedRows {A : Type} (f : A→WithGates Bool) : List A→List A→ℕ→WithGates (List A)
  | [],acc,spent=>⟨acc.reverse,spent⟩
  | x::xs,acc,spent=>let mark:=f x;markedRows f xs (if mark.result then x::acc else acc) (spent+mark.gates)

theorem marked_rows {A : Type} (f : A→WithGates Bool) (xs acc : List A) (spent H : ℕ) (cost : ∀x∈xs,(f x).gates≤H) :
    (markedRows f xs acc spent).result=acc.reverse++xs.filter (fun x=>(f x).result) ∧
    (markedRows f xs acc spent).gates≤spent+xs.length*H := by
  induction xs generalizing acc spent with
  | nil=>simp [markedRows]
  | cons x xs ih=>
    obtain ⟨v,c⟩:=ih (if (f x).result then x::acc else acc) (spent+(f x).gates)
       (fun y hy=>cost y (List.mem_cons_of_mem _ hy))
    have one:=cost x (List.mem_cons_self ..)
    constructor
    · simp only [markedRows,List.filter_cons,v];cases (f x).result <;> simp [List.append_assoc]
    · change (markedRows f xs _ _).gates≤_;apply c.trans
      simp only [List.length_cons,Nat.succ_mul];omega

def checkEdge {n a : ℕ} (ids : n≤2^a) (e : Edge n) (xs : List (Edge n)) : WithGates Bool :=
  let key:=fun t : Edge n=>fromNat (a+a) (edgeCode ids t).val
  let job:=find (key e) key xs 0
  ⟨job.result.isSome,job.gates⟩

theorem check_edge {n a} (ids : n≤2^a) (e : Edge n) (xs : List (Edge n)) :
    (checkEdge ids e xs).result=decide (e∈xs) ∧ (checkEdge ids e xs).gates≤xs.length*(6*a) := by
  let key:=fun t : Edge n=>fromNat (a+a) (edgeCode ids t).val
  have k (t : Edge n) : val (key t)=(edgeCode ids t).val:=fromNat_val _ _ (edgeCode ids t).isLt
  obtain ⟨valEq,cost⟩:=find_spec (key e) key xs 0
  simp_rw [k] at valEq
  have inj (t : Edge n) : (edgeCode ids t).val=(edgeCode ids e).val ↔ t=e:=by
    constructor
    · intro h;exact (edgeCode_inj ids) (Fin.ext h)
    · rintro rfl;rfl
  simp_rw [inj] at valEq
  constructor
  · change (find _ _ _ _).result.isSome=_;rw [valEq];apply Bool.eq_iff_iff.mpr;simp [List.find?_isSome]
  · change (find _ _ _ _).gates≤_
    apply cost.trans;rw [Nat.zero_add,show 3*(a+a)=6*a by omega]

end MatchingPTAS.Resources.Serial
