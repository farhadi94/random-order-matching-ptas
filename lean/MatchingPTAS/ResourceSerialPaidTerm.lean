import MatchingPTAS.ResourceSerialCacheVisits
import MatchingPTAS.ResourceSerialPosition

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

def cachedTerm {n v w} (ids:n≤2^v) (pol:ℕ→ℚ) (test:Finset (Edge n)→WithGates Bool)
    (K D l C j : ℕ) (S : Finset (Edge n)) (rate : Word w) : WithGates (Bool×Word w) :=
  let polys:=paidTermForm ids S K pol test
  let p:=(l+1)*tableSize D+1
  let g:=formulaBits p polys.1
  let z:=scaledCircuit C j g.result rate
  ⟨z.result,(queryWork test (supports S)+g.gates+z.gates)+polys.2⟩

def lookupBudget (D v : ℕ):=(2*(2^D)^3)*(2^D*(2*(D*(D*(6*v)))+1))

theorem cached_term {n v w} (ids:n≤2^v) (pol:ℕ→ℚ) (test:Finset (Edge n)→WithGates Bool)
    (K D l C j : ℕ) (S : Finset (Edge n)) (rate : Word w) (sz:S.card≤D) :
    let term:=integerTerm pol test K D l C j S rate
    let job:=cachedTerm ids pol test K D l C j S rate
    job.result=term.result ∧ job.gates≤term.gates+lookupBudget D v := by
  intro term job
  obtain ⟨equal,work⟩:=paid_term_form ids S K D pol test sz
  simp only [job,cachedTerm,term,integerTerm,equal]
  exact ⟨trivial,Nat.add_le_add_left work _⟩

def cachedPosition {n v w} (ids:n≤2^v) (es : List (Edge n)) (D K C l j : ℕ) (pol : ℕ→ℚ)
    (test : Finset (Edge n)→WithGates Bool) (rate : Word w) (z : Fin (es.length^j)) :=
  let digits:=tupleCheck (w:=w) z
  if digits.2.1 then
    let set:=gather es digits.1
    let term:=cachedTerm ids pol test K D l C j set.1 rate
    WithGates.mk term.result (digits.2.2+set.2+term.gates)
  else ⟨(false,fromNat w 0),digits.2.2⟩

theorem cached_position {n v w} (ids:n≤2^v) (es : List (Edge n)) (D K C l j : ℕ) (pol : ℕ→ℚ)
    (test : Finset (Edge n)→WithGates Bool) (rate : Word w) (z : Fin (es.length^j))
    (degree:j≤D) (safe:es.length<2^w) (addr:z.val<2^w) :
    let original:=position es D K C l j pol test rate z
    let update:=cachedPosition ids es D K C l j pol test rate z
    update.result=original.result ∧ update.gates≤original.gates+lookupBudget D v := by
  let ds:=tupleCheck (w:=w) z
  let key:=gather es ds.1
  obtain ⟨digits,_,_⟩:=tuple_check_all safe z addr
  obtain ⟨set,_⟩:=gather_set es ds.1 (finFunctionFinEquiv.symm z) digits safe.le
  have range:key.1.card≤D:=by
    rw [show key.1=_ from set];apply Finset.card_image_le.trans
    apply Finset.card_image_le.trans;simpa using degree
  have t:=cached_term ids pol test K D l C j key.1 rate range
  change (cachedTerm ..).result=(integerTerm ..).result ∧ (cachedTerm ..).gates≤(integerTerm ..).gates+lookupBudget D v at t
  dsimp only [ds,key] at t
  simp only [cachedPosition,position]
  split
  · exact ⟨t.1,(Nat.add_le_add_left t.2 _).trans_eq (Nat.add_assoc ..).symm⟩
  · exact ⟨rfl,Nat.le_add_right ..⟩

end MatchingPTAS.Resources.Serial
