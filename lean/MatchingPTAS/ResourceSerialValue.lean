import MatchingPTAS.ResourceSerialArchive
import MatchingPTAS.ResourceSerialCursor
import MatchingPTAS.ResourceFastMatching

/-! # Matching scores computed from retained records with bounded registers
The input lookup and every bounded addition are executed and charged. This
applies equally to local masks of the seed and to the EOF decoder. -/
namespace MatchingPTAS.Resources.Serial
open Improvement

def bankValue {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (units : Record n→ℕ) (e : Edge n) : WithGates ℕ :=
  let key:=fun u : Edge n=>fromNat (v+v) (edgeCode ids u).val
  let row:=find (key e) (fun r : Record n=>key r.edge) (retained bank) 0
  ⟨(row.result.map units).getD 0,row.gates⟩

theorem bank_value {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (units : Record n→ℕ) (e : Edge n) :
    (bankValue ids bank units e).result=retainedWeight bank units e ∧
    (bankValue ids bank units e).gates≤k*cap*(6*v):=stored_weight ids bank units e

def weightsSum {n : ℕ} (weight : Edge n→WithGates ℕ) (u : ℕ) :
    List (Edge n)→Word u→ℕ→WithGates (Word u)
  | [],tot,spent=>⟨tot,spent⟩
  | e::xs,tot,spent=>
    let z:=weight e
    let ad:=plus tot (fromNat u z.result) false
    weightsSum weight u xs ad.result.1 (spent+z.gates+ad.gates)

theorem weights_sum {n u H : ℕ} (weight : Edge n→WithGates ℕ) (xs : List (Edge n)) (start : Word u) (spent W : ℕ)
    (cost : ∀e∈xs,(weight e).gates≤H) (bounded : ∀e∈xs,(weight e).result≤W)
    (fit : val start+xs.length*W<2^u) :
    val (weightsSum weight u xs start spent).result=val start+(xs.map (fun e=>(weight e).result)).sum ∧
    (weightsSum weight u xs start spent).gates≤spent+xs.length*(H+5*u) := by
  induction xs generalizing start spent with
  | nil=>simp [weightsSum]
  | cons e xs ih=>
    have wt:=bounded e (List.mem_cons_self ..)
    have c:=cost e (List.mem_cons_self ..)
    rw [List.length_cons,Nat.add_mul,one_mul] at fit
    have one : (weight e).result<2^u:=by omega
    let a:=plus start (fromNat u (weight e).result) false
    have repr:=fromNat_val u (weight e).result one
    have correct : val a.result.1=val start+(weight e).result:=by
      change val (plus _ _ false).result.1=_
      rw [noCarry _ _ (by rw [repr];omega),repr]
    have nextFit : val a.result.1+xs.length*W<2^u:=by rw [correct];omega
    have gates : a.gates=5*u:=plus_gates _ _ _
    obtain ⟨value,bound⟩:=ih a.result.1 (spent+(weight e).gates+a.gates)
      (fun f hf=>cost f (List.mem_cons_of_mem _ hf)) (fun f hf=>bounded f (List.mem_cons_of_mem _ hf)) nextFit
    constructor
    · change val (weightsSum weight u xs a.result.1 _).result=_
      rw [value,correct];simp [Nat.add_assoc]
    · change (weightsSum weight u xs a.result.1 _).gates≤_
      apply bound.trans;rw [List.length_cons,Nat.add_mul,one_mul,gates];omega

theorem list_value {n} (w : Edge n→ℕ) (es : List (Edge n)) (simple : es.Nodup) :
    (es.map w).sum=value w es.toFinset := by
  induction es with
  | nil=>simp [value]
  | cons e es ih=>
    obtain ⟨absent,distinct⟩:=List.nodup_cons.mp simple
    simp [value,ih distinct,absent]

theorem retained_value {n k cap v u} (ids : n≤2^v) (bank : Bank n k cap) (units : Record n→ℕ)
    (S : Finset (Edge n)) (W : ℕ) (bound : ∀e∈S,retainedWeight bank units e≤W) (size : S.card*W<2^u) :
    let r:=weightsSum (bankValue ids bank units) u (edgeArray S) (zero u) 0
    val r.result=value (retainedWeight bank units) S ∧ r.gates≤S.card*(k*cap*(6*v)+5*u) := by
  intro r
  have duplicate : (edgeArray S).Nodup:=by simp [edgeArray]
  have same : (edgeArray S).toFinset=S:=by ext; simp
  have eq (e) := (bank_value ids bank units e).1
  obtain ⟨z,c⟩:=weights_sum (H:=k*cap*(6*v)) (bankValue ids bank units) (edgeArray S) (zero u) 0 W
    (fun e _=>(bank_value ids bank units e).2) (fun e h=>eq e ▸ bound e (mem_edgeArray.mp h)) (by simpa using size)
  refine ⟨?_,by simpa [r] using c⟩
  rw [z];simp only [val_zero,zero_add,eq,list_value _ _ duplicate,same]

end MatchingPTAS.Resources.Serial
