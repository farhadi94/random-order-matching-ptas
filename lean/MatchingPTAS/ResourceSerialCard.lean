import MatchingPTAS.ResourceSerialCursor
import MatchingPTAS.ResourceSerialCoins

namespace MatchingPTAS.Resources.Serial

def countRows {A : Type} (w : ℕ) : List A→Word w→ℕ→WithGates (Word w)
  | [],z,k=>⟨z,k⟩
  | _::xs,z,k=>let y:=plus z (fromNat w 1) false;countRows w xs y.result.1 (k+y.gates)

theorem count_rows {A : Type} (xs : List A) (w : ℕ) (z : Word w) (spent : ℕ)
    (fits : val z+xs.length<2^w) :
    val (countRows w xs z spent).result=val z+xs.length ∧ (countRows w xs z spent).gates=spent+xs.length*(5*w) := by
  induction xs generalizing z spent with
  | nil=>simp [countRows]
  | cons x xs ih=>
    rw [List.length_cons] at fits
    have one : 1<2^w:=by omega
    let y:=plus z (fromNat w 1) false
    have ev : val y.result.1=val z+1:=by
      change val (plus _ _ false).result.1=_
      rw [noCarry _ _ (by rw [fromNat_val _ _ one];omega),fromNat_val _ _ one]
    have work : y.gates=5*w:=plus_gates ..
    obtain ⟨eq,gt⟩:=ih y.result.1 (spent+y.gates) (by rw [ev];omega)
    change val (countRows w xs y.result.1 _).result=_ ∧ (countRows w xs y.result.1 _).gates=_
    constructor
    · rw [eq,ev,List.length_cons];omega
    · rw [gt,work,List.length_cons];ring

def listAtMost {A : Type} (w L : ℕ) (xs : List A) :=
  let count:=countRows w xs (fromNat w 0) 0
  let test:=below count.result (fromNat w (L+1))
  WithGates.mk test.result (count.gates+test.gates)

theorem list_at_most {A : Type} (w L : ℕ) (xs : List A) (size : xs.length<2^w) (limit : L+1<2^w) :
    (listAtMost w L xs).result=decide (xs.length≤L) ∧ (listAtMost w L xs).gates=xs.length*(5*w)+(6*w+1) := by
  have z:=fromNat_val w 0 (Nat.two_pow_pos w)
  obtain ⟨eq,ct⟩:=count_rows xs w (fromNat w 0) 0 (by simpa [z] using size)
  let count:=countRows w xs (fromNat w 0) 0
  obtain ⟨ev,gt⟩:=below_spec count.result (fromNat w (L+1))
  rw [z,Nat.zero_add] at eq
  change val count.result=_ at eq
  constructor
  · change (below count.result (fromNat w (L+1))).result=_
    apply Bool.eq_iff_iff.mpr;rw [ev];simp only [decide_eq_true_eq,eq,fromNat_val _ _ limit,Nat.lt_succ_iff]
  · change count.gates+(below count.result (fromNat w (L+1))).gates=_
    rw [gt];exact congrArg (·+(6*w+1)) (by simpa only [Nat.zero_add] using ct)

end MatchingPTAS.Resources.Serial
