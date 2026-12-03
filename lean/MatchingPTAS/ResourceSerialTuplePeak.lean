import MatchingPTAS.ResourceSerialTupleSpace
import MatchingPTAS.ResourceSerialOriginalCallback

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

theorem scale_work {w} (factor x : Word w) (j fee : ℕ) :
    (scalePower factor j x fee).gates≤fee+j*(w*(10*(w+w))):=by
  induction j generalizing x fee with
  | zero=>simp [scalePower]
  | succ j ih=>
    have c:(shortProduct x factor).gates≤w*(10*(w+w)):=(long_product x factor).2
    have t:=ih (shortProduct x factor).result (fee+(shortProduct x factor).gates)
    change (scalePower factor j (shortProduct x factor).result (fee+(shortProduct x factor).gates)).gates≤fee+(j+1)*(w*(10*(w+w)))
    rw [Nat.succ_mul j];omega

theorem scaled_work {w p} (C j : ℕ) (g : Word (tripleWidth p)) (rate : Word w) :
    (scaledCircuit C j g rate).gates≤2^(tripleWidth p)*(4*(w+1))+j*(w*(10*(w+w))) := by
  let word:=readROM (roundROM C p w) g
  have mem : word.gates+4*(w+1)=2^tripleWidth p*(4*(w+1)):=(rom_exact _ g).2
  have t:=scale_work rate (unpackSigned word.result).2 j 0
  change word.gates+(scalePower rate j (unpackSigned word.result).2 0).gates≤_
  omega

theorem term_work {n w} (pol:ℕ→ℚ) (test:Finset (Edge n)→WithGates Bool) (K D l C j H : ℕ)
    (S : Finset (Edge n)) (rate : Word w) (sz:S.card≤D) (callbacks:∀s⊆S,(test s).gates≤H)
    (lits:∀r∈tableLeaves pol D,bounded l (wire (.lit r))) :
    (integerTerm pol test K D l C j S rate).gates≤termGates D l H w j := by
  let p:=(l+1)*tableSize D+1
  let g:=formulaBits p (termRows pol (recalled (queryTable test (supports S))) K S)
  have cost:queryWork test (supports S)+g.gates≤2^D*H+tableSize D*formulaGate p:=
    (coefficient_bits pol test K D l H S sz callbacks lits).2.2
  exact (Nat.add_le_add cost (scaled_work C j g.result rate)).trans_eq (by unfold termGates;ring)

theorem tuple_peak {n w v} (ids:n≤2^v) (es:List (Edge n)) (D K C l H j : ℕ) (pol:ℕ→ℚ)
    (test:Finset (Edge n)→WithGates Bool) (rate:Word w) (z:Fin (es.length^j))
    (jfit:j≤D) (rows:es.length<2^w) (addr:z.val<2^w) (cb:∀S,S.card≤D→(test S).gates≤H)
    (lits:∀r∈tableLeaves pol D,bounded l (wire (.lit r))) :
    (cachedPosition ids es D K C l j pol test rate z).gates≤positionGates es.length D l H w D+lookupBudget D v:=by
  let ds:=tupleCheck (w:=w) z;let key:=gather es ds.1
  obtain ⟨digits,_,dc⟩:=tuple_check_all rows z addr
  obtain ⟨set,sc⟩:=gather_set es ds.1 (finFunctionFinEquiv.symm z) digits rows.le
  have sz:key.1.card≤D:=by
    rw [show key.1=_ from set];apply Finset.card_image_le.trans
    apply Finset.card_image_le.trans;simpa using jfit
  have t:=term_work pol test K D l C j H key.1 rate sz (fun s h=>cb s ((Finset.card_le_card h).trans sz)) lits
  have work:(position es D K C l j pol test rate z).gates≤positionGates es.length D l H w j:=by
    unfold position;change ((if ds.2.1 then _ else _) : WithGates (Bool×Word w)).gates≤_;split
    · exact Nat.add_le_add (Nat.add_le_add dc sc) t
    · change ds.2.2≤_;change ds.2.2≤_ at dc;unfold positionGates;omega
  have bound:positionGates es.length D l H w j≤positionGates es.length D l H w D:=by unfold positionGates termGates;dsimp only;gcongr
  exact (cached_position ids es D K C l j pol test rate z jfit rows addr).2.trans (Nat.add_le_add_right (work.trans bound) _)

end MatchingPTAS.Resources.Serial
