import MatchingPTAS.ResourceSerialROM
import MatchingPTAS.ResourceSerialJobScan

namespace MatchingPTAS.Resources.Serial

def mergeWords {w} (a b : Acc w) : WithGates (Acc w) :=
  let p:=plus a.positive b.positive false;let n:=plus a.negative b.negative false
  ⟨⟨p.result.1,n.result.1⟩,p.gates+n.gates⟩

theorem merge_words {w} (a b : Acc w) (fit : used a+used b<2^w) :
    used (mergeWords a b).result=used a+used b ∧ signed (mergeWords a b).result=signed a+signed b ∧
    (mergeWords a b).gates=10*w := by
  unfold used at fit
  have p:=noCarry a.positive b.positive (by omega)
  have n:=noCarry a.negative b.negative (by omega)
  simp only [used,signed,mergeWords,p,n,plus_gates,Nat.cast_add];omega

def addStages {w} : List (Acc w)→Acc w→ℕ→WithGates (Acc w)
  | [],s,spent=>⟨s,spent⟩
  | x::xs,s,spent=>let next:=mergeWords s x;addStages xs next.result (spent+next.gates)

theorem add_stages {w} (xs : List (Acc w)) (s : Acc w) (spent H : ℕ) (bounded : ∀x∈xs,used x≤H)
    (fit : used s+xs.length*H<2^w) :
    signed (addStages xs s spent).result=signed s+(xs.map signed).sum ∧
    (addStages xs s spent).gates=spent+xs.length*(10*w) := by
  induction xs generalizing s spent with
  | nil=>simp [addStages]
  | cons x xs ih=>
    have small:=bounded x (List.mem_cons_self ..)
    rw [List.length_cons,Nat.succ_mul] at fit
    obtain ⟨sz,ev,g⟩:=merge_words s x (by omega)
    obtain ⟨out,cost⟩:=ih (mergeWords s x).result (spent+(mergeWords s x).gates)
      (fun t ht=>bounded t (List.mem_cons_of_mem _ ht)) (by rw [sz];omega)
    constructor
    · change signed (addStages xs _ _).result=_;rw [out,ev];simp;omega
    · change (addStages xs _ _).gates=_;rw [cost,g,List.length_cons];ring

def signWord {w} (a : Acc w) : WithGates (Bool×Word w) :=
  let p:=difference a.positive a.negative;let n:=difference a.negative a.positive
  let choose:=muxWord p.result.2 p.result.1 n.result.1
  let neg:=gNot p.result.2
  ⟨(neg.result,choose.result),p.gates+n.gates+choose.gates+neg.gates⟩

theorem sign_word {w} (a : Acc w) :
    termValue (signWord a).result=signed a ∧ (signWord a).gates=16*w+1 := by
  let p:=difference a.positive a.negative;let n:=difference a.negative a.positive
  obtain ⟨mark,yes,cp⟩:=difference_spec a.positive a.negative
  obtain ⟨other,no,cn⟩:=difference_spec a.negative a.positive
  obtain ⟨chosen,c⟩:=muxWord_exact p.result.2 p.result.1 n.result.1
  constructor
  · change (if (!p.result.2)=true then -((val (muxWord p.result.2 p.result.1 n.result.1).result):ℤ) else ↑(val (muxWord p.result.2 p.result.1 n.result.1).result))=_
    rw [chosen]
    by_cases h:val a.negative≤val a.positive
    · have t:p.result.2=true:=mark.mpr h
      have v : val p.result.1=val a.positive-val a.negative:=yes t
      simp only [t,Bool.not_true,Bool.false_eq_true,↓reduceIte,v,signed];omega
    · have t:p.result.2=false:=Bool.eq_false_iff.mpr (fun v=>h (mark.mp v))
      have t1:n.result.2=true:=other.mpr (by omega)
      have v : val n.result.1=val a.negative-val a.positive:=no t1
      simp only [t,Bool.not_false,if_true,Bool.false_eq_true,↓reduceIte,v,signed];omega
  · change p.gates+n.gates+(muxWord p.result.2 p.result.1 n.result.1).gates+1=_
    rw [show p.gates=6*w from cp,show n.gates=6*w from cn,c];omega

end MatchingPTAS.Resources.Serial
