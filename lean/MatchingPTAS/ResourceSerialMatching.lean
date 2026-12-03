import MatchingPTAS.ResourceSerialView
import MatchingPTAS.ResourceFastMatching

/-! # Endpoint-level cost of candidate matching verification
The checked routine visits only the requested edge array. It is the same
compatibility predicate used by every candidate in the local and EOF searches. -/
namespace MatchingPTAS.Resources.Serial

def vertexEq {n v} (ids : n≤2^v) (a b : Fin n) := equal (vertexKey ids a) (vertexKey ids b)

theorem vertex_eq {n v} (ids : n≤2^v) (a b : Fin n) :
    (vertexEq ids a b).result=decide (a=b) ∧ (vertexEq ids a b).gates=3*v := by
  obtain ⟨h,c⟩:=equal_spec (vertexKey ids a) (vertexKey ids b)
  rw [show val (vertexKey ids a)=a.val from fromNat_val _ _ (a.isLt.trans_le ids),
      show val (vertexKey ids b)=b.val from fromNat_val _ _ (b.isLt.trans_le ids)] at h
  exact ⟨Bool.eq_iff_iff.mpr (by simpa [vertexEq,Fin.ext_iff] using h),c⟩

def edgeCompatible {n v} (ids : n≤2^v) (e f : Edge n) : WithGates Bool :=
  let ll:=vertexEq ids e.lo f.lo
  let lh:=vertexEq ids e.lo f.hi
  let hl:=vertexEq ids e.hi f.lo
  let hh:=vertexEq ids e.hi f.hi
  let identical:=gAnd ll.result hh.result
  let a:=gOr ll.result lh.result
  let b:=gOr hl.result hh.result
  let collide:=gOr a.result b.result
  let free:=gNot collide.result
  let yes:=gOr identical.result free.result
  ⟨yes.result,ll.gates+lh.gates+hl.gates+hh.gates+identical.gates+a.gates+b.gates+collide.gates+free.gates+yes.gates⟩

theorem compatibility_bits {n v} (ids : n≤2^v) (e f : Edge n) :
    (edgeCompatible ids e f).result=decide (compatible e f) ∧ (edgeCompatible ids e f).gates=12*v+6 := by
  have ll:=vertex_eq ids e.lo f.lo
  have lh:=vertex_eq ids e.lo f.hi
  have hl:=vertex_eq ids e.hi f.lo
  have hh:=vertex_eq ids e.hi f.hi
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp [edgeCompatible,gAnd,gOr,gNot,ll.1,lh.1,hl.1,hh.1,compatible,Edge.ext_iff]
    tauto
  · simp only [edgeCompatible,gAnd,gOr,gNot,ll.2,lh.2,hl.2,hh.2];omega

def checkAll (predicate : A→WithGates Bool) : List A→ℕ→WithGates Bool
  | [],spent=>⟨true,spent⟩
  | a::xs,spent=>
    let ok:=predicate a
    if ok.result then checkAll predicate xs (spent+ok.gates) else ⟨false,spent+ok.gates⟩

theorem check_all {A : Type} (f : A→WithGates Bool) (xs : List A) (spent H : ℕ) (cost : ∀a∈xs,(f a).gates≤H) :
    (checkAll f xs spent).result=xs.all (fun a=>(f a).result) ∧
    (checkAll f xs spent).gates≤spent+xs.length*H := by
  induction xs generalizing spent with
  | nil=>simp [checkAll]
  | cons a xs ih=>
    have one:=cost a (List.mem_cons_self ..)
    have tail:=ih (spent+(f a).gates) (fun x hx=>cost x (List.mem_cons_of_mem _ hx))
    cases h:(f a).result
    · simp [checkAll,h,Nat.add_mul];omega
    · simp only [checkAll,h,↓reduceIte,List.all_cons,Bool.true_and];refine ⟨tail.1,tail.2.trans ?_⟩
      rw [List.length_cons,Nat.add_mul];omega

def matchingCheck {n v} (ids : n≤2^v) (S : Finset (Edge n)) :=
  let xs:=edgeArray S
  checkAll (fun e=>checkAll (edgeCompatible ids e) xs 0) xs 0

theorem matching_check {n v} (ids : n≤2^v) (S : Finset (Edge n)) :
    (matchingCheck ids S).result=cleanArray S ∧ (matchingCheck ids S).gates≤S.card^2*(12*v+6) := by
  let xs:=edgeArray S
  let inner:=fun e=>checkAll (edgeCompatible ids e) xs 0
  have inspect (e : Edge n) : (inner e).result=xs.all (fun f=>decide (compatible e f)) ∧
      (inner e).gates≤xs.length*(12*v+6) := by
    have h:=check_all (edgeCompatible ids e) xs 0 (12*v+6) (fun f _=>(compatibility_bits ids e f).2.le)
    simpa [inner,(compatibility_bits ids e _).1] using h
  obtain ⟨a,c⟩:=check_all inner xs 0 (xs.length*(12*v+6)) (fun e _=>(inspect e).2)
  constructor
  · change (checkAll inner xs 0).result=xs.all _
    rw [a];simp only [(inspect _).1];rfl
  · simpa [matchingCheck,inner,xs,pow_two,Nat.mul_assoc] using c

end MatchingPTAS.Resources.Serial
