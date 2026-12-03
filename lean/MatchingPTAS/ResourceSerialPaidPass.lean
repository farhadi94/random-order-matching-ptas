import MatchingPTAS.ResourceSerialTrail

/-! # The state, output and resource meter on one tape
The same tape is used for the quotas, public colors, physical arrivals, boundary
operations and early exits. EOF is charged only at an extant physical frame. -/
namespace MatchingPTAS.Resources.Serial

variable {n k cap b c retry : ℕ}

def paidBind {A B : Type} (x : Trail A) (f : A→ℕ→Trail B×ℕ) : Trail B×ℕ :=
  match x.out with | none=>(⟨none,x.next⟩,0) | some a=>f a x.next

theorem paid_bind {A B : Type} (x : Trail A) (f : A→ℕ→Trail B×ℕ) (g : A→ℕ→Trail B)
    (limit : ℕ) (ok : ∀a j,(f a j).1=g a j ∧ (f a j).2≤limit) :
    (paidBind x f).1=x.after g ∧ (paidBind x f).2≤limit := by
  cases e:x.out with
  | none=>simp [paidBind,Trail.after,e]
  | some a=>simpa only [paidBind,Trail.after,e] using ok a x.next

def paidBody (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (tape : WordTape retry)
    (pay : Option (Frame n k cap b)→Operation n k→ℕ) (eof : Frame n k cap b→ℕ)
    (ss : List (Window k×Request)) (xs : List (Record n)) (plan : List (Window k×ℕ))
    (z : Vector (Finset (Fin n)) b) (i : ℕ) : Trail (Finset (Edge n))×ℕ :=
  if plan.length=ss.length then
    let start:=emptyFrame (cap:=cap) z
    let meter:=paidOps code guard tape pay (blockTrace plan xs) (if guard start then some start else none) i 0
    (meter.1.apply (fun s=>s.elim ∅ (unpackFrame code)),meter.2+((meter.1.out.join.map eof).getD 0))
  else (⟨some ∅,i⟩,0)

def paidPhysical (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request))
    (xs : List (Record n)) (tape : WordTape retry)
    (pay : Option (Frame n k cap b)→Operation n k→ℕ) (eof : Frame n k cap b→ℕ) :=
  paidBind (trail (planTree xs.length ss xs.length le_rfl) tape 0) fun plan j=>
    paidBind (trail colors tape j) fun z i=>paidBody code guard tape pay eof ss xs plan z i

theorem paid_pass (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request))
    (xs : List (Record n)) (tape : WordTape retry)
    (pay : Option (Frame n k cap b)→Operation n k→ℕ) (eof : Frame n k cap b→ℕ)
    (a bnd e : ℕ) (opcost : ∀s o,pay s o≤o.cost a bnd) (endcost : ∀s,eof s≤e) :
    let result:=paidPhysical code guard colors ss xs tape pay eof
    result.1=trail (physicalTree code guard colors ss xs) tape 0 ∧ result.2≤xs.length*a+ss.length*bnd+e := by
  dsimp only
  unfold physicalTree paidPhysical treeBudget
  erw [trail_then]
  apply paid_bind
  intro plan j
  erw [trail_then]
  apply paid_bind
  intro z i
  by_cases h:plan.length=ss.length
  · simp only [paidBody,if_pos h,dif_pos h,trail_lift,trail_map]
    let init:=emptyFrame (k:=k) (cap:=cap) z
    let s:=if guard init then some init else none
    let meter:=paidOps code guard tape pay (blockTrace plan xs) s i 0
    obtain ⟨same,cost⟩:=paid_ops code guard tape pay a bnd opcost (blockTrace plan xs) s i 0
    rw [trace_cost,h,Nat.zero_add] at cost
    have last: (meter.1.out.join.map eof).getD 0≤e := by
      cases h':meter.1.out.join with
      | none=>simp [h']
      | some f=>simpa [h'] using endcost f
    exact ⟨congrArg (Trail.apply _) same,Nat.add_le_add cost last⟩
  · simp [paidBody,h,trail]

theorem paid_pass_and_coins (code : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : CoinPlan (Vector (Finset (Fin n)) b) c) (ss : List (Window k×Request))
    (xs : List (Record n)) (tape : WordTape retry)
    (pay : Option (Frame n k cap b)→Operation n k→ℕ) (eof : Frame n k cap b→ℕ)
    (a bnd e coinBits : ℕ) (opcost : ∀s o,pay s o≤o.cost a bnd) (endcost : ∀s,eof s≤e)
    (width : (physicalTree code guard colors ss xs).widthBound coinBits) :
    let tree:=physicalTree code guard colors ss xs
    let meter:=paidPhysical code guard colors ss xs tape pay eof
    let runs:=serialTree tree tape 0 0
    meter.1.out=runs.1 ∧ runs.2+meter.2≤treeBudget xs.length ss.length k cap c*(retry*(2*(6*(coinBits+1)+1)))+
      (xs.length*a+ss.length*bnd+e) := by
  intro tree meter runs
  obtain ⟨p,q⟩:=paid_pass code guard colors ss xs tape pay eof a bnd e opcost endcost
  obtain ⟨out,cost⟩:=serial_tree_cost tree tape 0 0 coinBits width
  exact ⟨(congrArg Trail.out p).trans ((trail_out tree tape 0).trans out.symm),
    Nat.add_le_add (by simpa only [Nat.zero_add] using cost) q⟩

end MatchingPTAS.Resources.Serial
