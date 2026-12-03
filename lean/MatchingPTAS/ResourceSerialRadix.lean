import MatchingPTAS.ResourceSerialArithmetic
import MatchingPTAS.ResourceSerialCoins
import Mathlib.Algebra.BigOperators.Fin

namespace MatchingPTAS.Resources.Serial

/-- Decode the tuple number by repeated exact word division, as in the
canonical finite-function enumeration. No table of ambient tuples is built. -/
def radix {w} (base : Word w) : (j : ℕ)→Word w→WithGates (Fin j→Word w)
  | 0,_=>⟨Fin.elim0,0⟩
  | j+1,x=>let d:=divide base x;let tail:=radix base j d.result.1
           ⟨Fin.cases d.result.2 tail.result,d.gates+tail.gates⟩

theorem radix_digits {w} (base : Word w) (positive : 0<val base) (j : ℕ) (x : Word w) :
    (∀i : Fin j,val ((radix base j x).result i)=(val x/(val base)^i.val)%(val base)) ∧
    (radix base j x).gates=j*(w*(6*(w+1))) := by
  induction j generalizing x with
  | zero=>exact ⟨fun i=>i.elim0,by simp [radix]⟩
  | succ j ih=>
    let d:=divide base x
    obtain ⟨eq,small,c⟩:=divide_spec base positive x
    change val d.result.1*val base+val d.result.2=val x at eq
    change val d.result.2<val base at small
    have rem : val d.result.2=val x%val base:=by rw [←eq,Nat.add_mod];simp [Nat.mod_eq_of_lt small]
    have quo : val d.result.1=val x/val base:=by
      rw [←eq,Nat.add_comm,Nat.add_mul_div_right _ _ positive,Nat.div_eq_of_lt small,Nat.zero_add]
    obtain ⟨digits,cost⟩:=ih d.result.1
    constructor
    · intro i;refine Fin.cases ?_ (fun i=>?_) i
      · simpa [radix,d] using rem
      · change val ((radix base j d.result.1).result i)=_
        rw [digits,quo,Nat.div_div_eq_div_mul,Fin.val_succ,pow_succ']
    · change d.gates+(radix base j d.result.1).gates=_
      rw [cost,show d.gates=_ from c];ring

theorem tuple_wires {m j w} (mpos : 0<m) (baseFits : m<2^w) (z : Fin (m^j)) (indexFits : z.val<2^w) :
    let r:=radix (fromNat w m) j (fromNat w z.val)
    (∀i : Fin j,val (r.result i)=(finFunctionFinEquiv.symm z i).val) ∧ r.gates=j*(w*(6*(w+1))) := by
  obtain ⟨digits,c⟩:=radix_digits (fromNat w m) (by rwa [fromNat_val _ _ baseFits]) j (fromNat w z.val)
  refine ⟨fun i=>?_,c⟩
  rw [digits,fromNat_val _ _ indexFits,fromNat_val _ _ baseFits]
  rfl

end MatchingPTAS.Resources.Serial
