import MatchingPTAS.ResourceSerialGather
import MatchingPTAS.ResourceDecoder

namespace MatchingPTAS.Resources.Serial

def vertexDigit {w} (n : ℕ) (safe : n<2^w) (x : Word w) : WithGates (Option (Fin n)) :=
  let test:=below x (fromNat w n)
  if h:test.result=true then
    ⟨some ⟨val x,by
      obtain ⟨se,_⟩:=below_spec x (fromNat w n)
      have eq : (below x (fromNat w n)).result=true:=h
      rw [se,decide_eq_true_eq,fromNat_val _ _ safe] at eq;exact eq⟩,test.gates⟩
  else ⟨none,test.gates⟩

theorem vertex_digit {w} (n : ℕ) (safe:n<2^w) (x : Word w) :
    (vertexDigit n safe x).result=(if h:val x<n then some (⟨val x,h⟩:Fin n) else none) ∧
    (vertexDigit n safe x).gates=6*w+1:=by
  obtain ⟨eq,c⟩:=below_spec x (fromNat w n)
  have test : (below x (fromNat w n)).result=true↔val x<n:=by rw [eq,decide_eq_true_eq,fromNat_val _ _ safe]
  unfold vertexDigit;simp only;split_ifs with y z z
  · exact ⟨rfl,c⟩
  · exact False.elim (z (test.mp y))
  · exact False.elim (y (test.mpr z))
  · exact ⟨rfl,c⟩

def regionBits {n L w} (safe:n+1<2^w) (z : Fin ((n+1)^L)) :=
  let digits:=radix (fromNat w (n+1)) L (fromNat w z.val)
  let label:=fun i=>vertexDigit n ((Nat.lt_succ_self _).trans safe) (digits.result i)
  (((List.finRange L).filterMap (fun i=>(label i).result)).toFinset,digits.gates+∑i,(label i).gates)

theorem region_bits {n L w} (safe:n+1<2^w) (z : Fin ((n+1)^L)) (addr : z.val<2^w) :
    (regionBits safe z).1=region n L z ∧
    (regionBits safe z).2=L*(w*(6*(w+1)))+L*(6*w+1) := by
  let digits:=radix (fromNat w (n+1)) L (fromNat w z.val)
  let xs:Fin L→Fin (n+1):=finFunctionFinEquiv.symm z
  let label:=fun i=>vertexDigit n ((Nat.lt_succ_self _).trans safe) (digits.result i)
  obtain ⟨ds,dc⟩:=tuple_wires (Nat.succ_pos _) safe z addr
  have sem (i : Fin L): (label i).result=(if h:(xs i).val<n then some (⟨(xs i).val,h⟩:Fin n) else none):=by
    have g:=(vertex_digit n ((Nat.lt_succ_self _).trans safe) (digits.result i)).1
    have e : val (digits.result i)=(xs i).val:=ds i
    by_cases h:(xs i).val<n
    · have lo : val (digits.result i)<n:=by rw [e];exact h
      simpa only [label,dif_pos lo,dif_pos h] using g.trans (by simp [lo,h,e])
    · have bad:¬val (digits.result i)<n:=by rwa [e]
      simpa only [label,dif_neg h,dif_neg bad] using g
  constructor
  · ext e;change e∈((List.finRange L).filterMap (fun i=>(label i).result)).toFinset↔_
    simp only [List.mem_toFinset,List.mem_filterMap,List.mem_finRange,true_and,region,Finset.mem_biUnion,Finset.mem_univ]
    constructor <;> rintro ⟨i,hi⟩ <;> refine ⟨i,?_⟩
    · rw [sem] at hi
      change e∈(if h:(xs i).val<n then {(⟨(xs i).val,h⟩:Fin n)} else ∅)
      split_ifs with h <;> simp_all
    · rw [sem]
      change e∈(if h:(xs i).val<n then {(⟨(xs i).val,h⟩:Fin n)} else ∅) at hi
      split_ifs with h <;> simp_all
  · change digits.gates+(∑i,(label i).gates)=_
    rw [show digits.gates=_ from dc]
    simp only [label,fun i=>(vertex_digit n ((Nat.lt_succ_self _).trans safe) (digits.result i)).2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl

end MatchingPTAS.Resources.Serial
