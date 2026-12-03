import MatchingPTAS.ResourceSerialFormulas
import MatchingPTAS.ResourceSerialTermForm

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

private theorem pullLeaves (e : QFormula) (S : Finset ℚ) {P : ℚ→Prop}
    (x : e.allLeaves (·∈S)) (h : ∀z∈S,P z) : e.allLeaves P := by
  induction e with
  | lit q=>exact h q x
  | add l r il ir | mul l r il ir=>exact ⟨il x.1,ir x.2⟩

private theorem enlarge (e : QFormula) {p q : ℕ} (le : p≤q) (h : validWire p e) : validWire q e:=by
  have lift (x : Frac) (b:bounded p x) : bounded q x:=⟨b.1.trans (Nat.pow_le_pow_right (by decide) le),b.2.trans (Nat.pow_le_pow_right (by decide) le)⟩
  induction e with
  | lit r=>exact lift _ h
  | add l r il ir | mul l r il ir=>exact ⟨lift _ h.1,il h.2.1,ir h.2.2⟩

/-- All static arithmetic tables depend only on the degree-D polynomial
and the public support cap. Dynamic input to a leaf is one bit from the
physical rooted test, cached on the 2^D subgraphs of that support. -/
def coefficientBits {n} (pol : ℕ→ℚ) (test : Finset (Edge n)→WithGates Bool)
    (K D l : ℕ) (S : Finset (Edge n)) :=
  let table:=queryTable test (supports S)
  let e:=termRows pol (recalled table) K S
  let p:=(l+1)*tableSize D+1
  let g:=formulaBits p e
  (fractionFields p g.result,queryWork test (supports S)+g.gates)

theorem coefficient_bits {n} (pol : ℕ→ℚ) (test : Finset (Edge n)→WithGates Bool)
    (K D l H : ℕ) (S : Finset (Edge n)) (small : S.card≤D) (c : ∀s⊆S,(test s).gates≤H)
    (constants : ∀r∈tableLeaves pol D,bounded l (wire (.lit r))) :
    let out:=coefficientBits pol test K D l S
    let p:=(l+1)*tableSize D+1
    (out.1.1:ℚ)/out.1.2=tableCoeff pol (fun s=>if (test s).result then 1 else 0) K S ∧
      0<out.1.2 ∧ out.2≤2^D*H+tableSize D*formulaGate p := by
  intro out p
  let tab:=queryTable test (supports S)
  let form:=termRows pol (recalled tab) K S
  have formGood : Good (tableLeaves pol D) (tableSize D) form:=termRows_good pol (recalled tab) K D S small
  have limited:=internal_words form l (pullLeaves form _ formGood.leaves constants)
  have px:=enlarge form (Nat.mul_le_mul_left (l+1) formGood.size) limited
  obtain ⟨ev,cost⟩:=formula_bits ((l+1)*tableSize D) form px
  obtain ⟨target,bill⟩:=queried_coefficient pol test K D H S small c
  change fractionFields p (formulaBits p form).result=_ at ev
  change ((fractionFields p (formulaBits p form).result).1:ℚ)/(fractionFields p (formulaBits p form).result).2=_
     ∧ 0<(fractionFields p (formulaBits p form).result).2 ∧ queryWork test (supports S)+(formulaBits p form).gates≤_
  rw [ev]
  refine ⟨(wire_eval form).trans ((termRows_eval pol (recalled tab) K S).trans target),(wire form).pos,?_⟩
  exact Nat.add_le_add bill (cost.trans (Nat.mul_le_mul_right _ formGood.size))

end MatchingPTAS.Resources.Serial
