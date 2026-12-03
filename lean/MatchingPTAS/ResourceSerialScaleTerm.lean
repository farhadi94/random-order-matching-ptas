import MatchingPTAS.ResourceSerialCoefficient
import MatchingPTAS.ResourceSerialPower
import MatchingPTAS.ResourceSerialPhysical

namespace MatchingPTAS.Resources.Serial
open LocalPatterns QFormula

/-- The floor for a public common denominator is a Boolean lookup on the
short exact coefficient registers. Its output goes directly to the signed
stage register; the only dynamic multiplier is the physical stage clock. -/
def roundROM (C p w : ℕ) :=
  makeROM (tripleWidth p) (fun word=>
    let pair:=fractionFields p word
    let zi:=encoded C ((pair.1:ℚ)/pair.2)
    Word.bit (decide (zi<0)) (fromNat w zi.natAbs))

def unpackSigned : Word (w+1)→Bool×Word w | .bit b s=>(b,s)

def scaledCircuit {w p} (C j : ℕ) (g : Word (tripleWidth p)) (rate : Word w) :=
  let z:=readROM (roundROM C p w) g
  let s:=unpackSigned z.result
  let run:=scalePower rate j s.2 0
  WithGates.mk (s.1,run.result) (z.gates+run.gates)

theorem scaled_circuit {w p} (C j : ℕ) (g : Word (tripleWidth p)) (rate : Word w) (positive : 1≤val rate)
    (coef : ℚ) (semantic : let x:=fractionFields p g;(x.1:ℚ)/x.2=coef)
    (size : (encoded C coef).natAbs*(val rate)^j<2^w) :
    let scored:=scaledCircuit C j g rate
    termValue scored.result=encoded C coef*(val rate:ℤ)^j ∧
    scored.gates≤2^(tripleWidth p)*(4*(w+1))+j*(w*(10*(w+w))) := by
  let zi:=encoded C coef
  have one : 1≤(val rate)^j:=Nat.one_le_pow _ _ positive
  have small : zi.natAbs<2^w:=by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left zi.natAbs one).trans_lt size
  let f:=fun x : Word (tripleWidth p)=>let t:=fractionFields p x
                                      let q:=encoded C ((t.1:ℚ)/t.2)
                                      Word.bit (decide (q<0)) (fromNat w q.natAbs)
  let z:=readROM (roundROM C p w) g
  obtain ⟨eq,c⟩:=rom_exact f g
  have wire : z.result=Word.bit (decide (zi<0)) (fromNat w zi.natAbs):=by
    simpa only [z,roundROM,f,semantic,zi] using eq
  obtain ⟨ev,steps⟩:=scale_power rate (fromNat w zi.natAbs) j 0 positive
    (by simpa [fromNat_val _ _ small] using size)
  rw [fromNat_val _ _ small] at ev
  constructor
  · change termValue ((unpackSigned z.result).1,(scalePower rate j (unpackSigned z.result).2 0).result)=_
    rw [wire];simp only [unpackSigned,termValue,ev,Nat.cast_mul,Nat.cast_pow]
    change (if decide (zi<0)=true then -((zi.natAbs:ℤ)*(val rate:ℤ)^j) else (zi.natAbs:ℤ)*(val rate:ℤ)^j)=zi*(val rate:ℤ)^j
    by_cases h:zi<0
    · simp [h,Int.natCast_natAbs,abs_of_neg h]
    · simp [h,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt h)]
  · change z.gates+(scalePower rate j (unpackSigned z.result).2 0).gates≤_
    rw [wire];change z.gates+(scalePower rate j (fromNat w zi.natAbs) 0).gates≤_
    exact Nat.add_le_add (show z.gates≤_ from (Nat.le_add_right ..).trans c.le) (by simpa only [Nat.zero_add] using steps)

end MatchingPTAS.Resources.Serial
