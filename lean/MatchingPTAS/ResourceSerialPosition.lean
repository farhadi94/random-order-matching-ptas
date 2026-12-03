import MatchingPTAS.ResourceSerialGather
import MatchingPTAS.ResourceSerialTerm

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

def position {n w} (es : List (Edge n)) (D K C l j : ℕ) (pol : ℕ→ℚ)
    (test : Finset (Edge n)→WithGates Bool) (rate : Word w) (z : Fin (es.length^j)) :=
  let digits:=tupleCheck (w:=w) z
  if digits.2.1 then
    let set:=gather es digits.1
    let term:=integerTerm pol test K D l C j set.1 rate
    WithGates.mk term.result (digits.2.2+set.2+term.gates)
  else ⟨(false,fromNat w 0),digits.2.2⟩

def positionGates (m D l H w j : ℕ) :=
  j*(w*(6*(w+1)))+(j*j)*(6*w+1)+j*(m*(3*w))+termGates D l H w j

theorem position_spec {n w} (es : List (Edge n)) (D K C l H A j : ℕ) (pol : ℕ→ℚ)
    (test : Finset (Edge n)→WithGates Bool) (rate : Word w) (z : Fin (es.length^j))
    (degree : j≤D) (safe : es.length<2^w) (address : z.val<2^w) (positive : 1≤val rate)
    (cb : ∀S,S.card≤D→(test S).gates≤H)
    (palette : ∀S : Finset (Edge n),S.card≤D→(encoded C (tableCoeff pol (fun s=>if (test s).result then 1 else 0) K S)).natAbs≤A)
    (constants : ∀r∈tableLeaves pol D,bounded l (wire (.lit r))) (termSize : A*(val rate)^D<2^w) :
    let f:=finFunctionFinEquiv.symm z
    let S:=(tupleSet f).image es.get
    let term:=numerator 1 (val rate) D j (encoded C (tableCoeff pol (fun s=>if (test s).result then 1 else 0) K S))
    let out:=position es D K C l j pol test rate z
    termValue out.result=(if StrictMono f then term else 0) ∧
    (termValue out.result).natAbs≤A*(val rate)^D ∧ out.gates≤positionGates es.length D l H w j := by
  intro f S term out
  let digits:=tupleCheck (w:=w) z
  obtain ⟨d,mono,dc⟩:=tuple_check_all safe z address
  change digits.2.1=decide (StrictMono f) at mono
  change digits.2.2≤_ at dc
  let set:=gather es digits.1
  obtain ⟨eq,sc⟩:=gather_set es digits.1 f d safe.le
  change set.1=S at eq;change set.2≤_ at sc
  have ss : S.card≤D:=by
    have sz : (tupleSet f).card≤j:=(Finset.card_image_le.trans_eq (by simp))
    exact (Finset.card_image_le.trans sz).trans degree
  have gs : set.1.card≤D:=eq ▸ ss
  have bound : (encoded C (tableCoeff pol (fun s=>if (test s).result then 1 else 0) K set.1)).natAbs*(val rate)^j≤A*(val rate)^D:=
    Nat.mul_le_mul (palette _ gs) (Nat.pow_le_pow_right positive degree)
  let job:=integerTerm pol test K D l C j set.1 rate
  obtain ⟨value,cost⟩:=integer_term pol test K D l C j H set.1 rate positive gs
    (fun s hs=>cb s ((Finset.card_le_card hs).trans gs)) constants (bound.trans_lt termSize)
  change termValue job.result=_ at value;change job.gates≤_ at cost
  by_cases h:StrictMono f
  · have pass : digits.2.1=true:=by simp [mono,h]
    have enc : out=⟨job.result,digits.2.2+set.2+job.gates⟩:=by
      unfold out position;change (if digits.2.1 then _ else _)=_;simp only [pass,if_true]
      rfl
    rw [enc,if_pos h]
    have expected:termValue job.result=term:=by simpa only [term,←eq] using value
    refine ⟨expected,?_,(Nat.add_le_add (Nat.add_le_add dc sc) cost)⟩
    rw [value];simpa [numerator,Int.natAbs_mul] using bound
  · have fail : digits.2.1=false:=by simp [mono,h]
    have enc : out=⟨(false,fromNat w 0),digits.2.2⟩:=by
      unfold out position;change (if digits.2.1 then _ else _)=_;simp only [fail,Bool.false_eq_true,↓reduceIte]
      rfl
    rw [enc,if_neg h]
    simp only [termValue,Bool.false_eq_true,↓reduceIte,fromNat_val _ _ (Nat.two_pow_pos w),Nat.cast_zero,Int.natAbs_zero,Nat.zero_le,true_and]
    unfold positionGates;omega

end MatchingPTAS.Resources.Serial
