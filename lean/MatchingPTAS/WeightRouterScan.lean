import MatchingPTAS.WeightSerialKeys
import MatchingPTAS.WeightSerialMaximum
import MatchingPTAS.WeightSerialRound
import MatchingPTAS.WeightRouterLimits

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightSparseBank Finset
variable {n b : ℕ}

def gateFilter {A : Type} (pred : A→WithGates Bool) : List A→WithGates (List A)
  | []=>⟨[],0⟩
  | x::xs=>
    let first:=pred x
    let rest:=gateFilter pred xs
    ⟨if first.result then x::rest.result else rest.result,first.gates+rest.gates⟩

theorem gate_filter {A : Type} (p : A→WithGates Bool) (xs : List A) (cost : ℕ) (bounded:∀x∈xs,(p x).gates≤cost) :
    (gateFilter p xs).result=xs.filter (fun x=>(p x).result) ∧ (gateFilter p xs).gates≤xs.length*cost := by
  induction xs with
  | nil=>simp [gateFilter]
  | cons x xs ih=>
    have rest:=ih (fun y h=>bounded y (List.mem_cons_of_mem _ h))
    exact ⟨by simp only [gateFilter,rest.1,List.filter_cons],(Nat.add_le_add (bounded x List.mem_cons_self) rest.2).trans_eq (by simp [Nat.succ_mul,Nat.add_comm])⟩

def present (k : Key b) : List (Key b)→WithGates Bool
  | []=>⟨false,0⟩
  | y::ys=>
    let cmp:=compareKey k y
    let rest:=present k ys
    let out:=gOr cmp.result rest.result
    ⟨out.result,cmp.gates+rest.gates+out.gates⟩

theorem key_present (k : Key b) (xs : List (Key b)) (w : ℕ) (a:keyWidth k≤w) (bounded:∀l∈xs,keyWidth l≤w) :
    ((present k xs).result=true ↔ k∈xs) ∧ (present k xs).gates≤xs.length*(3*b+3*w+5) := by
  induction xs with
  | nil=>simp [present]
  | cons l xs ih=>
    have rest:=ih (fun y h=>bounded y (List.mem_cons_of_mem _ h))
    have cmp:=compare_key k l
    refine ⟨?_,?_⟩
    · change ((compareKey k l).result || (present k xs).result)=true ↔ _
      rw [Bool.or_eq_true,cmp.1,rest.1,List.mem_cons]
    · change (compareKey k l).gates+(present k xs).gates+1≤_
      rw [cmp.2,List.length_cons,Nat.succ_mul (n:=xs.length)]
      have bound:=max_le a (bounded l List.mem_cons_self)
      omega

def missing (xs : List (Key b)) (k : Key b) :=
  let gate:=present k xs
  (⟨!gate.result,gate.gates+1⟩ : WithGates Bool)

def readUnits (x : Record n) : List (Key b) → WithGates (List (Key b × ℕ))
  | []=>⟨[],0⟩
  | k::ks=>
    let unit:=serialUnits k x
    let rest:=readUnits x ks
    ⟨(k,val unit.result)::rest.result,unit.gates+rest.gates⟩

theorem read_units (hb : 0<b) (x : Record n) (ks : List (Key b)) (cost : ℕ)
    (bound:∀k∈ks,roundGates b (rowBits x) (exponent k).natAbs≤cost) :
    (readUnits x ks).result=ks.map (fun k=>(k,units b k.1 k.2 x.weight)) ∧ (readUnits x ks).gates≤ks.length*cost := by
  induction ks with
  | nil=>simp [readUnits]
  | cons k ks ih=>
    have rest:=ih (fun y h=>bound y (List.mem_cons_of_mem _ h))
    have first:=serial_units k x hb
    refine ⟨by simp only [readUnits,first.1,rest.1,List.map_cons],?_⟩
    exact (Nat.add_le_add (first.2.trans (bound k List.mem_cons_self)) rest.2).trans_eq (by simp [Nat.succ_mul,Nat.add_comm])

structure BankUpdate (b : ℕ) where
  maximum : ℚ
  keys : List (Key b)
  forwarded : List (Key b × ℕ)

def serialUpdate (b : ℕ) (old : List (Key b)) (m : ℚ) (x : Record n) :=
  let new:=serialMaximum m x
  let hits:=makeHitKeys b x
  let enabled:=serialEnabled n b new.result
  let oldKept:=gateFilter enabled old
  let sent:=gateFilter enabled hits.result
  let born:=gateFilter (missing old) sent.result
  let data:=readUnits x sent.result
  (⟨⟨new.result,oldKept.result++born.result,data.result⟩,
    new.gates+hits.gates+oldKept.gates+sent.gates+born.gates+data.gates⟩ : WithGates (BankUpdate b))

def updateGates (b B v count addr j : ℕ) :=
  maximumGates B B+classGates b B+b*offsetGates b B+
    count*retireGates b B v j+b*retireGates b B v j+
    b*(count*(3*b+3*addr+5)+1)+b*roundGates b B j

end MatchingPTAS.WeightBlocks
