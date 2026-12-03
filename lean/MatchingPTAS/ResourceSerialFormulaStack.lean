import MatchingPTAS.ResourceSerialCoefficient
import MatchingPTAS.ResourceSerialLoopRegister

namespace MatchingPTAS.Resources.Serial
open QFormula

inductive FormulaOp where
  | literal : ℚ→FormulaOp
  | operation : Bool→FormulaOp

def instructions : QFormula→List FormulaOp
  | .lit q=>[.literal q]
  | .add x y=>instructions x++instructions y++[.operation false]
  | .mul x y=>instructions x++instructions y++[.operation true]

def postEval (p : ℕ) : List FormulaOp→List (Word (tripleWidth p))→ℕ→WithGates (List (Word (tripleWidth p)))
  | [],s,paid=>⟨s,paid⟩
  | .literal q::ops,s,paid=>postEval p ops (fractionBits p q.num q.den::s) paid
  | .operation times::ops,b::a::s,paid=>
    let y:=readROM (arithmeticROM p times) (join a b)
    postEval p ops (y.result::s) (paid+y.gates)
  | .operation _::_,s,paid=>⟨s,paid⟩

theorem formula_stack (p : ℕ) (f : QFormula) (after : List FormulaOp)
    (s : List (Word (tripleWidth p))) (paid : ℕ) :
    postEval p (instructions f++after) s paid=
    postEval p after ((formulaBits p f).result::s) (paid+(formulaBits p f).gates) ∧
    (instructions f).length=f.nodes := by
  have size (u : QFormula) : (instructions u).length=u.nodes:=by
    induction u with
    | lit q=>rfl
    | add u v hu hv | mul u v hu hv=>simp [instructions,nodes,hu,hv,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  refine ⟨?_,size f⟩
  induction f generalizing after paid s with
  | lit q=>simp [instructions,postEval,formulaBits]
  | add x y ix iy | mul x y ix iy=>
    simp only [instructions,List.append_assoc,List.singleton_append]
    rw [ix,iy]
    simp [postEval,formulaBits,Nat.add_assoc]

/-- Every prefix of a valid program, including an interrupted invocation,
can be suspended using at most one word for every syntax node. -/
theorem prefix_stack_size (p : ℕ) (ops : List FormulaOp) (s : List (Word (tripleWidth p))) (paid : ℕ) :
    (postEval p ops s paid).result.length≤s.length+ops.length := by
  induction ops generalizing s paid with
  | nil=>simp [postEval]
  | cons o os ih=>
    cases o with
    | literal q=>
      apply (ih _ _).trans; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    | operation op=>
      cases s with
      | nil=>simp [postEval]
      | cons b s=>cases s with
        | nil=>simp [postEval]
        | cons a s=>
          apply (ih _ _).trans; simp;omega

theorem coefficient_stack {n} (D K l : ℕ) (S : Finset (Edge n)) (pol:ℕ→ℚ) (f:Finset (Edge n)→Bool)
    (small:S.card≤D) (first rest : List FormulaOp)
    (decomp:instructions (termRows pol f K S)=first++rest) :
    let p:=(l+1)*tableSize D+1
    let state:=(postEval p first [] 0).result
    state.length*tripleWidth p≤tableSize D*tripleWidth p := by
  intro p state
  have len:state.length≤first.length:=by simpa [state] using prefix_stack_size p first [] 0
  have whole:=congrArg List.length decomp
  rw [List.length_append,(formula_stack p (termRows pol f K S) [] [] 0).2] at whole
  have bounded:=(termRows_good pol f K D S small).size
  exact Nat.mul_le_mul_right _ ((len.trans (by omega : first.length≤(termRows pol f K S).nodes)).trans bounded)

end MatchingPTAS.Resources.Serial
