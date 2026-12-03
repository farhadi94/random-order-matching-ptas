import MatchingPTAS.ResourceSerialArithmetic
import MatchingPTAS.ResourceBitCost
/-! # Two comparisons implement each actual bounded-retry rational coin
The extra high zero wire handles the endpoint d=2^w without an overflow. -/
namespace MatchingPTAS.Resources.Serial

def fromNat : (w z : ℕ) → Word w
  | 0,_=>.nil
  | w+1,z=>.bit (decide (z%2=1)) (fromNat w (z/2))

theorem fromNat_val (w z : ℕ) (size : z<2^w) : val (fromNat w z)=z := by
  induction w generalizing z with
  | zero=>simp only [pow_zero] at size;change 0=z;omega
  | succ w ih=>
    have h : z/2<2^w:=by rw [pow_succ] at size;omega
    simp only [fromNat,val,ih _ h]
    have b : bit (decide (z%2=1))=z%2:=by by_cases e:z%2=1 <;> simp [e,bit] <;> omega
    rw [b];omega

def below {w} (x y : Word w) : WithGates Bool :=
  let d:=difference x y
  let b:=gNot d.result.2
  ⟨b.result,d.gates+b.gates⟩

theorem below_spec {w} (x y : Word w) :
    (below x y).result=decide (val x<val y) ∧ (below x y).gates=6*w+1 := by
  obtain ⟨cp,_,sz⟩:=difference_spec x y
  constructor
  · cases eq:(difference x y).result.2 with
    | false=>have h:¬val y≤val x:=by intro he;have:=cp.2 he;simp [eq] at this
             simp [below,gNot,eq,Nat.lt_of_not_ge h]
    | true=>have h:=cp.1 eq;simp [below,gNot,eq,Nat.not_lt.mpr h]
  · simp [below,gNot,sz]

def retry {w : ℕ} (a d : Word (w+1)) : (t : ℕ) → (Fin t → Word w) → WithGates (Option Bool)
  | 0,_=>⟨none,0⟩
  | t+1,z=>
    let inRange:=below (widen (z 0)) d
    if inRange.result then
      let yes:=below (widen (z 0)) a
      ⟨some yes.result,inRange.gates+yes.gates⟩
    else
      let more:=retry a d t (fun i=>z i.succ)
      ⟨more.result,inRange.gates+more.gates⟩

theorem retry_spec {w} (a d : Word (w+1)) (t : ℕ) (z : Fin t→Word w) :
    (retry a d t z).result=Resources.draw (val a) (val d) (2^w) t (fun i=>⟨val (z i),val_lt (z i)⟩) ∧
    (retry a d t z).gates≤t*(2*(6*(w+1)+1)) := by
  induction t with
  | zero=>simp [retry,Resources.draw]
  | succ t ih=>
    obtain ⟨first,firstCost⟩:=below_spec (widen (z 0)) d
    obtain ⟨hit,hitCost⟩:=below_spec (widen (z 0)) a
    rw [widen_val] at first hit
    by_cases ok : val (z 0)<val d
    · simp [retry,Resources.draw,first,hit,firstCost,hitCost,ok,Nat.succ_mul]
    · obtain ⟨value,cost⟩:=ih (fun i=>z i.succ)
      simp only [retry,Resources.draw,first,ok,decide_false,if_false,Bool.false_eq_true,firstCost,value,true_and]
      nlinarith only [cost]

/-- This is the exact costed coin primitive at every exposed adaptive node
with arbitrary numerator/denominator register values of the public width. -/
theorem retry_draw (a d w : ℕ) (aFit : a≤2^w) (dFit : d≤2^w) (t : ℕ) (z : Fin t→Fin (2^w)) :
    let u:=fromNat (w+1) a
    let v:=fromNat (w+1) d
    let bits:=fun i=>fromNat w (z i).val
    (retry u v t bits).result=Resources.draw a d (2^w) t z ∧
    (retry u v t bits).gates≤t*(2*(6*(w+1)+1)) := by
  intro u v bits
  have h:2^w<2^(w+1):=by rw [pow_succ];have:=Nat.two_pow_pos w;omega
  obtain ⟨r,c⟩:=retry_spec u v t bits
  refine ⟨?_,c⟩
  dsimp only [u,v] at r
  rw [fromNat_val (w+1) a (aFit.trans_lt h),fromNat_val (w+1) d (dFit.trans_lt h)] at r
  rw [r];congr 1;funext i
  apply Fin.ext;exact fromNat_val w (z i).val (z i).isLt

end MatchingPTAS.Resources.Serial
