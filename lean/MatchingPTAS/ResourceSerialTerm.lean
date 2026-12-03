import MatchingPTAS.ResourceSerialScaleTerm

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

def integerTerm {n w} (pol : ℕ→ℚ) (test : Finset (Edge n)→WithGates Bool) (K D l C j : ℕ)
    (S : Finset (Edge n)) (rate : Word w) : WithGates (Bool × Word w) :=
  let table:=queryTable test (supports S)
  let p:=(l+1)*tableSize D+1
  let g:=formulaBits p (termRows pol (recalled table) K S)
  let scale:=scaledCircuit C j g.result rate
  ⟨scale.result,queryWork test (supports S)+g.gates+scale.gates⟩

def termGates (D l H w j : ℕ) :=
  let p:=(l+1)*tableSize D+1
  2^D*H+tableSize D*formulaGate p+2^(tripleWidth p)*(4*(w+1))+j*(w*(10*(w+w)))

theorem integer_term {n w} (pol : ℕ→ℚ) (test : Finset (Edge n)→WithGates Bool) (K D l C j H : ℕ)
    (S : Finset (Edge n)) (rate : Word w) (positive : 1≤val rate) (small : S.card≤D)
    (callback : ∀s⊆S,(test s).gates≤H) (constants : ∀r∈tableLeaves pol D,bounded l (wire (.lit r)))
    (magnitude : (encoded C (tableCoeff pol (fun s=>if (test s).result then 1 else 0) K S)).natAbs*(val rate)^j<2^w) :
    let z:=integerTerm pol test K D l C j S rate
    termValue z.result=numerator 1 (val rate) D j (encoded C (tableCoeff pol (fun s=>if (test s).result then 1 else 0) K S)) ∧
    z.gates≤termGates D l H w j := by
  let tab:=queryTable test (supports S)
  let p:=(l+1)*tableSize D+1
  let g:=formulaBits p (termRows pol (recalled tab) K S)
  let co:=tableCoeff pol (fun s=>if (test s).result then 1 else 0) K S
  let out:=scaledCircuit C j g.result rate
  obtain ⟨eq,_,cost⟩:=coefficient_bits pol test K D l H S small callback constants
  change ((fractionFields p g.result).1:ℚ)/(fractionFields p g.result).2=co at eq
  change queryWork test (supports S)+g.gates≤2^D*H+tableSize D*formulaGate p at cost
  obtain ⟨ev,sc⟩:=scaled_circuit C j g.result rate positive co eq magnitude
  refine ⟨?_,?_⟩
  · change termValue out.result=numerator 1 (val rate) D j (encoded C co)
    simpa [out,numerator] using ev
  · change queryWork test (supports S)+g.gates+out.gates≤_
    unfold termGates;change _≤2^D*H+tableSize D*formulaGate p+2^(tripleWidth p)*(4*(w+1))+j*(w*(10*(w+w)))
    change out.gates≤2^(tripleWidth p)*(4*(w+1))+j*(w*(10*(w+w))) at sc
    exact (Nat.add_le_add cost sc).trans_eq (by omega)

end MatchingPTAS.Resources.Serial
