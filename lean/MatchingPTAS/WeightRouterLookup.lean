import MatchingPTAS.WeightRouterScan

/-! Rescanning bounded tables to dispatch each surviving key requires no
random-access assumption. Payloads are references to already allocated
bounded-copy states, or the newly rounded positive integers. -/
namespace MatchingPTAS.WeightBlocks
open Resources.Serial
variable {b : ℕ} {A Z : Type}

def lookupKey (k : Key b) : List (Key b×A)→WithGates (Option A)
  | []=>⟨none,0⟩
  | (l,v)::xs=>
    let cmp:=compareKey k l
    if cmp.result then ⟨some v,cmp.gates+1⟩
    else let rest:=lookupKey k xs;⟨rest.result,cmp.gates+1+rest.gates⟩

theorem lookup_key (k : Key b) (xs : List (Key b×A)) (w : ℕ)
    (keyBound:keyWidth k≤w) (old:∀p∈xs,keyWidth p.1≤w) :
    (lookupKey k xs).result=xs.lookup k ∧ (lookupKey k xs).gates≤xs.length*(3*b+3*w+5) := by
  induction xs with
  | nil=>simp [lookupKey]
  | cons p xs ih=>
    obtain ⟨l,v⟩:=p
    have tail:=ih (fun p hp=>old p (List.mem_cons_of_mem _ hp))
    have near : max (keyWidth k) (keyWidth l)≤w:=max_le keyBound (old (l,v) List.mem_cons_self)
    have score:=compare_key k l
    have cmp : (compareKey k l).gates+1≤3*b+3*w+5:=by rw [score.2];omega
    have width:(xs.length+1)*(3*b+3*w+5)=xs.length*(3*b+3*w+5)+(3*b+3*w+5):=Nat.succ_mul ..
    by_cases same:k=l
    · have yes: (compareKey k l).result=true:=score.1.mpr same
      have eq:(k==l)=true:=beq_iff_eq.mpr same
      simp only [lookupKey,List.lookup_cons,yes,eq,if_true,List.length_cons,true_and,width]
      exact cmp.trans (Nat.le_add_left ..)
    · have no: (compareKey k l).result=false:=Bool.eq_false_of_not_eq_true (fun h=>same (score.1.mp h))
      have eq:(k==l)=false:=beq_eq_false_iff_ne.mpr same
      simp only [lookupKey,List.lookup_cons,no,eq,Bool.false_eq_true,if_false,List.length_cons,width,tail.1,true_and]
      exact (Nat.add_le_add cmp tail.2).trans_eq (Nat.add_comm ..)

def appointments (old : List (Key b×A)) (fresh : List (Key b×Z)) : List (Key b)→WithGates (List (Key b×Option A×Option Z))
  | []=>⟨[],0⟩
  | k::ks=>
    let state:=lookupKey k old
    let offer:=lookupKey k fresh
    let rest:=appointments old fresh ks
    ⟨(k,state.result,offer.result)::rest.result,state.gates+offer.gates+rest.gates⟩

theorem appointments_exact (old : List (Key b×A)) (fresh : List (Key b×Z)) (ks : List (Key b)) (w : ℕ)
    (o:∀p∈old,keyWidth p.1≤w) (f:∀p∈fresh,keyWidth p.1≤w) (keys:∀k∈ks,keyWidth k≤w) :
    (appointments old fresh ks).result=ks.map (fun k=>(k,old.lookup k,fresh.lookup k)) ∧
    (appointments old fresh ks).gates≤ks.length*((old.length+fresh.length)*(3*b+3*w+5)) := by
  induction ks with
  | nil=>simp [appointments]
  | cons k ks ih=>
    have tail:=ih (fun l hl=>keys l (List.mem_cons_of_mem _ hl))
    have kWidth:=keys k List.mem_cons_self
    have state:=lookup_key k old w kWidth o
    have offer:=lookup_key k fresh w kWidth f
    refine ⟨by simp only [appointments,List.map_cons,state.1,offer.1,tail.1],?_⟩
    change (lookupKey k old).gates+(lookupKey k fresh).gates+(appointments old fresh ks).gates≤_
    exact (Nat.add_le_add (Nat.add_le_add state.2 offer.2) tail.2).trans_eq (by rw [List.length_cons,Nat.succ_mul (n:=ks.length),Nat.add_mul];omega)

end MatchingPTAS.WeightBlocks
