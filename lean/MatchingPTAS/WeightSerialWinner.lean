import MatchingPTAS.ResourceSerialChoose
import MatchingPTAS.WeightDecoded

/-! Select the heaviest offset using the exact tie rule of the decoder.
Each comparison recomputes at most two sums of rational labels. -/
namespace MatchingPTAS.WeightBlocks
open Resources.Serial

def selectBest {α : Type} (score : α→WithGates Fraction) : List α→WithGates (Option α)
  | []=>⟨none,0⟩
  | a::xs=>
    let rest:=selectBest score xs
    match rest.result with
    | none=>⟨some a,rest.gates⟩
    | some old=>
      let p:=score old
      let q:=score a
      let newer:=atMost p.result q.result
      ⟨some (if newer.result then a else old),rest.gates+p.gates+q.gates+newer.gates⟩

theorem select_best {α : Type} (score : α→WithGates Fraction) (value : α→ℚ) (w cap : ℕ) (xs : List α)
    (valid : ∀x∈xs,let z:=score x
      z.result.value=value x ∧ 0<val z.result.den ∧ z.result.width≤w ∧ z.gates≤cap) :
    (selectBest score xs).result=xs.argmax value ∧
      (selectBest score xs).gates≤xs.length*(2*cap+(20*w+6)*(w+w)) := by
  induction xs with
  | nil=>simp [selectBest]
  | cons a xs ih=>
    obtain ⟨same,work⟩:=ih (fun x hx=>valid x (List.mem_cons_of_mem _ hx))
    obtain ⟨aa,ap,aw,ac⟩:=valid a (List.mem_cons_self ..)
    cases choice:(selectBest score xs).result with
    | none=>
      have eo:=same.symm.trans choice
      constructor
      · simp only [selectBest,choice,List.argmax_cons,eo]
      · simp only [selectBest,choice,List.length_cons]
        exact work.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    | some old=>
      have eo:=same.symm.trans choice
      have member : old∈xs:=List.argmax_mem (show old∈xs.argmax value from eo)
      obtain ⟨ba,bp,bw,bc⟩:=valid old (List.mem_cons_of_mem _ member)
      have cmp:=compare_fraction (score old).result (score a).result bp ap
      have price : (atMost (score old).result (score a).result).gates≤(20*w+6)*(w+w):=by
        apply cmp.2.trans
        gcongr
      constructor
      · simp only [selectBest,choice,List.argmax_cons,eo,cmp.1,aa,ba]
        by_cases new : value old≤value a <;> simp [new,lt_of_not_ge,not_lt_of_ge]
      · simp only [selectBest,choice,List.length_cons]
        rw [Nat.succ_mul xs.length]
        omega

end MatchingPTAS.WeightBlocks
