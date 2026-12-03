import MatchingPTAS.ResourceSerialArchive
import MatchingPTAS.ResourceView

/-! # Actual streaming breadth-first search for a rooted estimator
At each layer there are exactly two vertex sets, the old layer and its growing
successor. They are deduplicated lists of physical identifiers, with explicit
serial Boolean equality tests and a tail-recursive physical edge traversal. -/
namespace MatchingPTAS.Resources.Serial

def vertexKey {n v : ℕ} (_ids : n≤2^v) (u : Fin n) : Word v := fromNat v u.val

structure Vertices (n : ℕ) where
  rows : List (Fin n)
  simple : rows.Nodup

theorem Vertices.length_le {n} (x : Vertices n) : x.rows.length≤n := by
  simpa [List.toFinset_card_of_nodup x.simple] using Finset.card_le_univ x.rows.toFinset

def readVertex {n v} (ids : n≤2^v) (x : Vertices n) (a : Fin n) : WithGates Bool :=
  let r:=find (vertexKey ids a) (vertexKey ids) x.rows 0
  ⟨r.result.isSome,r.gates⟩

theorem read_vertex {n v} (ids : n≤2^v) (x : Vertices n) (a : Fin n) :
    ((readVertex ids x a).result=true ↔ a∈x.rows) ∧ (readVertex ids x a).gates≤n*(3*v) := by
  have code (b : Fin n) : val (vertexKey ids b)=b.val:=fromNat_val _ _ (b.isLt.trans_le ids)
  obtain ⟨semantic,bound⟩:=find_spec (vertexKey ids a) (vertexKey ids) x.rows 0
  simp_rw [code] at semantic
  constructor
  · change (find _ _ _ _).result.isSome=true ↔ _
    rw [semantic,List.find?_isSome];simp
    exact ⟨fun ⟨x,hx,h⟩=>(Fin.ext h : x=a) ▸ hx,fun ha=>⟨a,ha,rfl⟩⟩
  · calc
      (readVertex ids x a).gates≤x.rows.length*(3*v):=by simpa [readVertex] using bound
      _≤n*(3*v):=Nat.mul_le_mul_right _ x.length_le

def addVertex {n v} (ids : n≤2^v) (x : Vertices n) (a : Fin n) : WithGates (Vertices n) :=
  let r:=readVertex ids x a
  if h : r.result then ⟨x,r.gates⟩ else
    ⟨⟨a::x.rows,List.nodup_cons.mpr ⟨fun ha=>h ((read_vertex ids x a).1.2 ha),x.simple⟩⟩,r.gates⟩

theorem add_vertex {n v} (ids : n≤2^v) (x : Vertices n) (a : Fin n) :
    (addVertex ids x a).result.rows.toFinset=insert a x.rows.toFinset ∧ (addVertex ids x a).gates≤n*(3*v) := by
  have h:=read_vertex ids x a
  by_cases b:(readVertex ids x a).result=true
  · have mem:=h.1.1 b
    simp [addVertex,b,mem,h.2]
  · simp [addVertex,b,h.2]

def visitEdge {n v} (ids : n≤2^v) (old active : Vertices n) (e : Edge n) : WithGates (Vertices n) :=
  let lo:=readVertex ids old e.lo
  let hi:=readVertex ids old e.hi
  let take:=gOr lo.result hi.result
  if take.result then
    let right:=addVertex ids active e.hi
    let left:=addVertex ids right.result e.lo
    ⟨left.result,lo.gates+hi.gates+take.gates+right.gates+left.gates⟩
  else ⟨active,lo.gates+hi.gates+take.gates⟩

theorem visit_spec {n v} (ids : n≤2^v) (old active : Vertices n) (e : Edge n) :
    (visitEdge ids old active e).result.rows.toFinset=offer old.rows.toFinset active.rows.toFinset e ∧
    (visitEdge ids old active e).gates≤4*(n*(3*v))+1 := by
  obtain ⟨lo,lc⟩:=read_vertex ids old e.lo
  obtain ⟨hi,hc⟩:=read_vertex ids old e.hi
  have iff : ((readVertex ids old e.lo).result || (readVertex ids old e.hi).result)=true ↔
      e.lo∈old.rows.toFinset ∨ e.hi∈old.rows.toFinset := by simp [lo,hi]
  obtain ⟨eqr,rc⟩:=add_vertex ids active e.hi
  obtain ⟨eql,ac⟩:=add_vertex ids (addVertex ids active e.hi).result e.lo
  by_cases take : e.lo∈old.rows.toFinset ∨ e.hi∈old.rows.toFinset
  · simp only [visitEdge,gOr,iff.2 take,↓reduceIte,offer,take,eql,eqr,true_and];omega
  · have nope : ((readVertex ids old e.lo).result || (readVertex ids old e.hi).result)=false :=
      Bool.eq_false_iff.mpr (fun h=>take (iff.1 h))
    simp only [visitEdge,gOr,nope,Bool.false_eq_true,↓reduceIte,offer,take,true_and];omega

def pass {n v} (ids : n≤2^v) (old : Vertices n) : List (Edge n)→Vertices n→ℕ→WithGates (Vertices n)
  | [],active,spent=>⟨active,spent⟩
  | e::es,active,spent=>
    let s:=visitEdge ids old active e
    pass ids old es s.result (spent+s.gates)

theorem pass_spec {n v} (ids : n≤2^v) (old : Vertices n) (es : List (Edge n)) (active : Vertices n) (spent : ℕ) :
    (pass ids old es active spent).result.rows.toFinset=es.foldl (offer old.rows.toFinset) active.rows.toFinset ∧
    (pass ids old es active spent).gates≤spent+es.length*(4*(n*(3*v))+1) := by
  induction es generalizing active spent with
  | nil=>simp [pass]
  | cons e es ih=>
    obtain ⟨update,work⟩:=visit_spec ids old active e
    obtain ⟨values,cost⟩:=ih (visitEdge ids old active e).result (spent+(visitEdge ids old active e).gates)
    refine ⟨?_,?_⟩
    · simpa only [pass,List.foldl_cons,update] using values
    · change (pass ids old es _ _).gates≤_
      exact cost.trans (by rw [List.length_cons,Nat.add_mul];omega)

def grow {n v} (ids : n≤2^v) (es : List (Edge n)) : ℕ→Vertices n→ℕ→WithGates (Vertices n)
  | 0,old,spent=>⟨old,spent⟩
  | j+1,old,spent=>
    let r:=pass ids old es old spent
    grow ids es j r.result r.gates

theorem grow_spec {n v} (ids : n≤2^v) (es : List (Edge n)) (radius : ℕ) (origin : Fin n) :
    let start : Vertices n:=⟨[origin],by simp⟩
    (grow ids es radius start 0).result.rows.toFinset=layers es origin radius ∧
    (grow ids es radius start 0).gates≤radius*(es.length*(4*(n*(3*v))+1)) := by
  intro start
  have all (r : ℕ) (s : Vertices n) (spent : ℕ) :
      (grow ids es r s spent).result.rows.toFinset=(layer es)^[r] s.rows.toFinset ∧
      (grow ids es r s spent).gates≤spent+r*(es.length*(4*(n*(3*v))+1)) := by
    induction r generalizing s spent with
    | zero=>simp [grow]
    | succ r ih=>
      let a:=pass ids s es s spent
      obtain ⟨z,c⟩:=pass_spec ids s es s spent
      obtain ⟨value,bound⟩:=ih a.result a.gates
      change a.result.rows.toFinset=layer es s.rows.toFinset at z
      change a.gates≤_ at c
      constructor
      · simpa only [grow,Function.iterate_succ_apply,a,z] using value
      · change (grow ids es r a.result a.gates).gates≤_
        apply bound.trans;rw [Nat.add_mul];omega
  have l (j : ℕ) : (layer es)^[j] ({origin}:Finset (Fin n))=layers es origin j:=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [Function.iterate_succ_apply',ih,layers]
  simpa [start,l] using all radius start 0

end MatchingPTAS.Resources.Serial
