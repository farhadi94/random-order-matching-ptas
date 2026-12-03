import MatchingPTAS.WeightRouterTrueScore

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial

def fieldLiteral (k:ℕ):PowerRow:=⟨indexBits k,fromNat _ k⟩

/-- Scan the two little-endian word tapes in order. At digit j, a set bit
selects the fixed binary index literal j+1. The current header can then
overwrite the previous one. No logarithm of an input field is evaluated. -/
def readHeader : {k:ℕ}→Word k→Word k→ℕ→PowerRow→GateSpace PowerRow
  | _,.nil,.nil,_,old=>⟨⟨old,0⟩,old.width⟩
  | _,.bit x xs,.bit y ys,j,old=>
    let active:=gOr x y
    let val:=fieldLiteral (j+1)
    let next:=if active.result then val else old
    let run:=readHeader xs ys (j+1) next
    ⟨⟨run.run.result,run.run.gates+active.gates+old.width+val.width+2⟩,
      max run.peak (old.width+val.width+3)⟩

theorem read_header {k} (x y:Word k) (j:ℕ) (old:PowerRow) :
    let m:=max (val x) (val y);let z:=readHeader x y j old
    z.run.result=(if m=0 then old else fieldLiteral (j+Nat.log 2 m+1)):=by
  induction x generalizing j old with
  | nil=>cases y;rfl
  | @bit k l ls ih=>
    cases y with
    |bit r rs=>
      let t:=max (val ls) (val rs)
      let m:=max (val (.bit l ls)) (val (.bit r rs))
      have highEq:=ih rs (j+1) (if (gOr l r).result then fieldLiteral (j+1) else old)
      change (readHeader ls rs (j+1) _).run.result=if m=0 then old else fieldLiteral (j+Nat.log 2 m+1)
      dsimp only at highEq;rw [highEq]
      by_cases h:t=0
      · have zl:val ls=0:=by dsimp [t] at h;omega
        have zr:val rs=0:=by dsimp [t] at h;omega
        cases l <;> cases r <;> simp [t,m,val,bit,gOr,zl,zr]
      · have bl:bit l≤1:=by cases l <;> decide
        have br:bit r≤1:=by cases r <;> decide
        have lower:2*t≤m:=by change 2*max (val ls) (val rs)≤max (bit l+2*val ls) (bit r+2*val rs);omega
        have upper:m≤2*t+1:=by change max (bit l+2*val ls) (bit r+2*val rs)≤2*max (val ls) (val rs)+1;omega
        have p:2≤m:=by omega
        have half:m/2=t:=by omega
        have log:Nat.log 2 m=Nat.log 2 t+1:=(Nat.log_of_one_lt_of_le (by decide) p).trans (by rw [half])
        change (if t=0 then _ else fieldLiteral ((j+1)+Nat.log 2 t+1)) = _
        rw [if_neg h,if_neg (by omega : m≠0),log];congr 1;omega

theorem read_header_cost {k} (x y:Word k) (j B:ℕ) (old:PowerRow) (xs:j+k≤B) (size:old.width≤B+2) :
    let z:=readHeader x y j old
    z.run.gates≤k*(2*(B+2)+3) ∧ z.peak≤2*(B+2)+3:=by
  induction x generalizing j old with
  |nil=>cases y;exact ⟨Nat.zero_le _,by change old.width≤_;omega⟩
  |@bit k l ls ih=>
    cases y with
    |bit r rs=>
      let new:=fieldLiteral (j+1);let next:=if (gOr l r).result then new else old
      have bound:new.width≤B+2:=by change Nat.log 2 (j+1)+1≤_;have := Nat.log_le_self 2 (j+1);omega
      have nr:next.width≤B+2:=by unfold next;split <;> assumption
      have ⟨work,room⟩:=ih rs (j+1) next (by omega) nr
      constructor
      · change (readHeader ls rs (j+1) next).run.gates+1+old.width+new.width+2≤_
        rw [Nat.succ_mul];omega
      · change max (readHeader ls rs (j+1) next).peak (old.width+new.width+3)≤_
        exact max_le room (by omega)

theorem original_header {n B} (r:Record n) (x y:Word B)
    (num:val x=r.weight.num.natAbs) (den:val y=r.weight.den) :
    let z:=readHeader x y 0 (fieldLiteral 1)
    z.run.result=widthField r ∧ z.run.gates≤B*(2*(B+2)+3) ∧ z.peak≤2*(B+2)+3:=by
  obtain ⟨cost,space⟩:=read_header_cost x y 0 B (fieldLiteral 1) (by omega)
    (by change indexBits 1≤_;norm_num [indexBits])
  refine ⟨?_,cost,space⟩
  have exactH:=read_header x y 0 (fieldLiteral 1)
  dsimp only at exactH
  rw [num,den,if_neg (by have:=r.weight.den_pos;omega)] at exactH
  rw [exactH,Nat.zero_add]
  change fieldLiteral (Nat.log 2 (max _ _)+1)=fieldLiteral (max (Nat.log 2 _) (Nat.log 2 _)+1)
  rw [Nat.log_monotone.map_max]

end MatchingPTAS.WeightBlocks
