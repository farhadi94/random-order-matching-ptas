import MatchingPTAS.ResourceSerialSort
import MatchingPTAS.ResourceSerialTrim
import MatchingPTAS.ResourceSerialEnumerate

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

def lessID {n a} (ids:n≤2^a) (x y:Fin n) :=difference (vertexKey ids y) (vertexKey ids x)

theorem less_id {n a} (ids:n≤2^a) (x y:Fin n) : (lessID ids x y).result.2=decide (x≤y) ∧ (lessID ids x y).gates=6*a:=by
  obtain ⟨order,_,fee⟩:=difference_spec (vertexKey ids y) (vertexKey ids x)
  have value (v:Fin n):val (vertexKey ids v)=v.val:=fromNat_val _ _ (v.isLt.trans_le ids)
  rw [value,value] at order
  exact ⟨Bool.eq_iff_iff.mpr (order.trans (by simp)),fee⟩

def hasID {n a} (ids:n≤2^a) (v:Fin n) (xs:List (Fin n)) :=
  let r:=find (vertexKey ids v) (vertexKey ids) xs 0
  WithGates.mk r.result.isSome r.gates
theorem has_id {n a} (ids:n≤2^a) (v:Fin n) (xs:List (Fin n)) :
    (hasID ids v xs).result=decide (v∈xs) ∧ (hasID ids v xs).gates≤xs.length*(3*a):=by
  have code (z:Fin n):val (vertexKey ids z)=z.val:=fromNat_val _ _ (z.isLt.trans_le ids)
  obtain ⟨hit,fee⟩:=find_spec (vertexKey ids v) (vertexKey ids) xs 0
  simp_rw [code] at hit
  refine ⟨Bool.eq_iff_iff.mpr ?_,by simpa [hasID] using fee⟩
  change (find _ _ _ _).result.isSome=true ↔ _
  rw [hit,List.find?_isSome];simp
  exact ⟨fun ⟨x,hx,e⟩=>(Fin.ext e : x=v) ▸ hx,fun h=>⟨v,h,rfl⟩⟩

def insertID {n a} (ids : n≤2^a) (e : Fin n) : List (Fin n)→WithGates (List (Fin n))
  | []=>⟨[e],0⟩
  | f::fs=>let t:=lessID ids e f
           if t.result.2 then ⟨e::f::fs,t.gates⟩ else
             let q:=insertID ids e fs;⟨f::q.result,t.gates+q.gates⟩

theorem insert_id {n a} (ids : n≤2^a) (e : Fin n) (xs : List (Fin n)) :
    (insertID ids e xs).result=xs.orderedInsert (fun p q=>p≤q) e ∧
    (insertID ids e xs).gates≤xs.length*(6*a) := by
  induction xs with
  | nil=>simp [insertID]
  | cons f fs ih=>
    obtain ⟨ev,g⟩:=less_id ids e f
    by_cases h:e≤f
    · simp [insertID,ev,g,h,List.orderedInsert,Nat.succ_mul]
    · have no : (lessID ids e f).result.2=false:= by simp [ev,h]
      simp only [insertID,no,Bool.false_eq_true,↓reduceIte,List.orderedInsert_cons,if_neg h,ih.1,g,List.length_cons]
      constructor
      · trivial
      · rw [show (fs.length+1)*(6*a)=fs.length*(6*a)+(6*a) by ring];have t:=ih.2;omega

def sortIDs {n a} (ids : n≤2^a) : List (Fin n)→WithGates (List (Fin n))
  | []=>⟨[],0⟩
  | x::xs=>let prior:=sortIDs ids xs;let next:=insertID ids x prior.result
           ⟨next.result,prior.gates+next.gates⟩

theorem sort_ids {n a} (ids : n≤2^a) (xs : List (Fin n)) :
    (sortIDs ids xs).result=xs.insertionSort (fun p q=>p≤q) ∧
    (sortIDs ids xs).gates≤xs.length^2*(6*a) := by
  induction xs with
  | nil=>simp [sortIDs,List.insertionSort]
  | cons f fs ih=>
    let old:=sortIDs ids fs
    obtain ⟨val,c⟩:=insert_id ids f old.result
    have len : old.result.length=fs.length:=by rw [show old.result=_ from ih.1];simp
    constructor
    · change (insertID ids f old.result).result=_
      rw [val,show old.result=_ from ih.1];rfl
    · change old.gates+(insertID ids f old.result).gates≤_
      rw [len] at c
      have a0:=Nat.add_le_add ih.2 c
      apply a0.trans;rw [List.length_cons]
      exact (by nlinarith only [Nat.zero_le (6*a),Nat.zero_le (fs.length*(6*a)) ])

def uniqueIDs {n a} (ids : n≤2^a) : List (Fin n)→WithGates (List (Fin n))
  | []=>⟨[],0⟩
  | e::xs=>let rest:=uniqueIDs ids xs;let old:=hasID ids e rest.result
           ⟨if old.result then rest.result else e::rest.result,rest.gates+old.gates⟩

theorem unique_ids {n a} (ids : n≤2^a) (xs : List (Fin n)) :
    (uniqueIDs ids xs).result=xs.dedup ∧ (uniqueIDs ids xs).gates≤xs.length^2*(3*a) := by
  induction xs with
  | nil=>simp [uniqueIDs]
  | cons x xs ih=>
    let r:=uniqueIDs ids xs
    obtain ⟨eq,c⟩:=has_id ids x r.result
    have e : r.result=xs.dedup:=ih.1
    rw [e] at eq c
    constructor
    · simp only [uniqueIDs,ih.1,eq]
      by_cases h:x∈xs
      · simp [h,List.dedup_cons_of_mem h]
      · simp [h,List.dedup_cons_of_notMem h]
    · change r.gates+(hasID ids x r.result).gates≤_
      have tc:(hasID ids x r.result).gates≤xs.length*(3*a):=by
        rw [e];exact c.trans (Nat.mul_le_mul_right _ (List.dedup_sublist xs).length_le)
      apply (Nat.add_le_add ih.2 tc).trans
      rw [List.length_cons];nlinarith only [Nat.zero_le (3*a),Nat.zero_le (xs.length*(3*a))]


def endsList {n} (xs:List (Edge n)) :=xs.flatMap (fun e=>[e.lo,e.hi])
def endpointRows {n a} (ids:n≤2^a) (xs:List (Edge n)) :=
  let u:=uniqueIDs ids (endsList xs);let next:=sortIDs ids u.result
  WithGates.mk next.result (u.gates+next.gates)

theorem endpoint_rows {n a} (ids:n≤2^a) (xs:List (Edge n)) :
    (endpointRows ids xs).result=(verticesEnum (coveredVertices xs.toFinset)).rows ∧
    (endpointRows ids xs).gates≤(2*xs.length)^2*(9*a):=by
  let vs:=endsList xs;let u:=uniqueIDs ids vs
  obtain ⟨uq,uc⟩:=unique_ids ids vs
  obtain ⟨sorted,cost⟩:=sort_ids ids u.result
  have size:vs.length=2*xs.length:=by simp [vs,endsList,List.length_flatMap];ring
  have eq:u.result.toFinset=coveredVertices xs.toFinset:=by
    ext v;rw [List.mem_toFinset,show u.result=vs.dedup from uq,List.mem_dedup,mem_coveredVertices]
    simp only [List.mem_toFinset,vs,endsList,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,Edge.Incident]
  let ys:=u.result.insertionSort (·≤·)
  have perm:ys.Perm u.result:=List.perm_insertionSort ..
  have nd:u.result.Nodup:=uq ▸ List.nodup_dedup _
  have same:ys.toFinset=u.result.toFinset:=by ext v;simpa using perm.mem_iff (a:=v)
  have fixed:=(List.toFinset_sort (r:=(·≤·)) (perm.nodup_iff.mpr nd)).mpr (List.pairwise_insertionSort (r:=(·≤·)) u.result)
  rw [same,eq] at fixed
  have short:u.result.length≤2*xs.length:=by rw [show u.result=_ from uq,←size];exact (List.dedup_sublist _).length_le
  constructor
  · exact sorted.trans fixed.symm
  · change (uniqueIDs ids vs).gates+(sortIDs ids u.result).gates≤_
    rw [size] at uc
    exact (Nat.add_le_add uc (cost.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left short 2)))).trans_eq (by ring)
end MatchingPTAS.Resources.Serial
