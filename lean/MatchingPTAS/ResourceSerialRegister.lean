import MatchingPTAS.ResourceSerialCoins
import MatchingPTAS.ResourcePhysicalStage

/-! Signed fixed-denominator counters for the two physical endpoint updates.
Arithmetic uses only comparisons and ripple additions or subtractions. -/
namespace MatchingPTAS.Resources.Serial
variable {w n : ℕ}

def signValue (a : Bool×Word w) : ℤ :=
  if a.1 then -(val a.2:ℤ) else (val a.2:ℤ)

def signedAdd (a b : Bool×Word w) : WithGates (Bool×Word w) :=
  let different:=gXor a.1 b.1
  if different.result then
    let left:=difference a.2 b.2
    if left.result.2 then ⟨(a.1,left.result.1),different.gates+left.gates⟩ else
      let right:=difference b.2 a.2
      ⟨(b.1,right.result.1),different.gates+left.gates+right.gates⟩
  else
    let both:=plus a.2 b.2 false
    ⟨(a.1,both.result.1),different.gates+both.gates⟩

theorem signed_add (a b : Bool×Word w) (room : val a.2+val b.2<2^w) :
    signValue (signedAdd a b).result=signValue a+signValue b ∧ (signedAdd a b).gates≤12*w+1 := by
  obtain ⟨ac,ad,ag⟩:=difference_spec a.2 b.2
  obtain ⟨bc,bd,bg⟩:=difference_spec b.2 a.2
  have both:=plus_value a.2 b.2 false
  have added : val (plus a.2 b.2 false).result.1=val a.2+val b.2:=by
    cases c:(plus a.2 b.2 false).result.2 <;> simp [c,bit] at both <;> omega
  have cost:=plus_gates a.2 b.2 false
  cases sa:a.1 <;> cases sb:b.1
  all_goals simp only [signedAdd,signValue,gXor,sa,sb,Bool.xor_self,Bool.false_eq_true,
    Bool.xor_false,Bool.xor_true,Bool.not_false,if_false,if_true,added,cost,ag,bg]
  all_goals first | (constructor <;> omega) | skip
  all_goals by_cases hi : val b.2≤val a.2
  all_goals first
    | (have e:=ac.mpr hi;have h:=ad e;simp [e,h];omega)
    | (have e:=Bool.eq_false_iff.mpr (fun eq=>hi (ac.mp eq));have h:=bd (bc.mpr (by omega))
       simp [e,h];omega)

def loadValue (D : ℕ) (x : Bool×Word w) : ℚ := (signValue x:ℚ)/D

theorem add_load (D : ℕ) (a b : Bool×Word w) (room : val a.2+val b.2<2^w) :
    loadValue D (signedAdd a b).result=loadValue D a+loadValue D b ∧
      (signedAdd a b).gates≤12*w+1 := by
  obtain ⟨eq,cost⟩:=signed_add a b room
  exact ⟨by simp [loadValue,eq,add_div],cost⟩

def addEndpoints (active : Finset (Fin n)) (loads fees : Vector (Bool×Word w) n) (e : Edge n) :
    WithGates (Vector (Bool×Word w) n) :=
  if e.lo∈active ∧ e.hi∈active then
    let lo:=signedAdd loads[e.lo.val] fees[e.hi.val]
    let hi:=signedAdd loads[e.hi.val] fees[e.lo.val]
    ⟨(loads.set e.lo.val lo.result).set e.hi.val hi.result,lo.gates+hi.gates⟩
  else ⟨loads,0⟩

theorem add_endpoints (D : ℕ) (active : Finset (Fin n)) (loads fees : Vector (Bool×Word w) n) (e : Edge n)
    (fitsLo : val loads[e.lo.val].2+val fees[e.hi.val].2<2^w)
    (fitsHi : val loads[e.hi.val].2+val fees[e.lo.val].2<2^w) :
    (addEndpoints active loads fees e).result.map (loadValue D) =
      updateQ active (fun i=>loadValue D fees[i.val]) (loads.map (loadValue D)) e ∧
    (addEndpoints active loads fees e).gates≤2*(12*w+1) := by
  by_cases use:e.lo∈active ∧ e.hi∈active
  · obtain ⟨lo,lc⟩:=add_load D _ _ fitsLo
    obtain ⟨hi,hc⟩:=add_load D _ _ fitsHi
    constructor
    · simp only [addEndpoints,updateQ,if_pos use,Vector.map_set,Vector.getElem_map,lo,hi]
    · simp only [addEndpoints,if_pos use];omega
  · simp [addEndpoints,updateQ,use]

end MatchingPTAS.Resources.Serial
