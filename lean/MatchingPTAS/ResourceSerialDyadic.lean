import MatchingPTAS.ResourceSerialScoreWidth
import MatchingPTAS.ResourceSerialCoins

/-! # The geometric inverse-rate register
Scan candidate output bit positions. A power of two is a single literal
wire; an overflowing comparison key is known to fail. -/
namespace MatchingPTAS.Resources.Serial
open Concentration

def powerLE {w} (x : Word w) (e : ℕ) : WithGates Bool :=
  if e<w then
    let a:=difference x (fromNat w (2^e));⟨a.result.2,a.gates⟩
  else ⟨false,0⟩

theorem power_le {w} (x : Word w) (e : ℕ) :
    (powerLE x e).result=decide (2^e≤val x) ∧ (powerLE x e).gates≤6*w:=by
  by_cases lt:e<w
  · obtain ⟨eq,_,c⟩:=difference_spec x (fromNat w (2^e))
    have fit:2^e<(2:ℕ)^w:=Nat.pow_lt_pow_right (by decide) lt
    rw [fromNat_val _ _ fit] at eq
    constructor
    · simp only [powerLE,lt,if_true];apply Bool.eq_iff_iff.mpr;simpa only [decide_eq_true_eq] using eq
    · simp [powerLE,lt,c]
  · have no : ¬2^e≤val x:=Nat.not_le_of_lt ((val_lt x).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [powerLE,lt,no]

def cutScan {w} (x : Word w) (M : ℕ) : ℕ→ℕ→WithGates (Word w)
  | 0,spent=>⟨fromNat w 1,spent⟩
  | j+1,spent=>
    let ok:=powerLE x (M*j)
    if ok.result then ⟨fromNat w (2^j),spent+ok.gates⟩
    else cutScan x M j (spent+ok.gates)

/-- On a w-bit positive threshold the dyadic cutoff is returned in at
most w comparisons of w-bit words. Both counters in this loop are public. -/
theorem cut_scan {w} (x : Word w) (M : ℕ) (hM:0<M) (hn:0<val x) :
    val (cutScan x M w 0).result=dyadicCutoff M (val x) ∧ (cutScan x M w 0).gates≤w*(6*w) := by
  let a:=Nat.log (2^M) (val x)
  have base:1<(2:ℕ)^M:=Nat.one_lt_pow (by omega) (by decide)
  have powOK : (2^M)^a≤val x:=Nat.pow_log_le_self _ (by omega)
  have top : a<w:=by
    have am:a≤M*a:=(Nat.le_mul_of_pos_left _ hM)
    have one : 2^a≤2^(M*a):=Nat.pow_le_pow_right (by decide) am
    rw [pow_mul] at one
    have lim:2^a<(2:ℕ)^w:=(one.trans powOK).trans_lt (val_lt x)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lim
  have pass (j : ℕ) : (powerLE x (M*j)).result=true ↔ j≤a:=by
    rw [(power_le x _).1,decide_eq_true_eq,pow_mul]
    exact (Nat.le_log_iff_pow_le base (by omega)).symm
  have scan (j spent : ℕ) (gt:a<j) :
      val (cutScan x M j spent).result=2^a ∧ (cutScan x M j spent).gates≤spent+j*(6*w):=by
    induction j generalizing spent with
    | zero=>omega
    | succ j ih=>
      have c:=(power_le x (M*j)).2
      by_cases h:j≤a
      · have e:j=a:=by omega
        subst j
        have yes:=(pass a).mpr (le_refl a)
        simp only [cutScan,yes,if_true,fromNat_val _ _ (Nat.pow_lt_pow_right (by decide : 1<2) top),true_and]
        rw [Nat.succ_mul a];omega
      · have no: (powerLE x (M*j)).result=false:=Bool.eq_false_iff.mpr (fun y=>h ((pass j).mp y))
        obtain ⟨out,cost⟩:=ih (spent+(powerLE x (M*j)).gates) (by omega)
        simp only [cutScan,no,Bool.false_eq_true,↓reduceIte]
        refine ⟨out,cost.trans ?_⟩;rw [Nat.succ_mul j];omega
  simpa only [Nat.zero_add,dyadicCutoff] using scan w 0 top

end MatchingPTAS.Resources.Serial
