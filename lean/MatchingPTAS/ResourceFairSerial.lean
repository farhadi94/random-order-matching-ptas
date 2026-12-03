import MatchingPTAS.ResourceFairPrefixBits
import MatchingPTAS.ResourceSerialTree

/-! Bit-serial evaluation of the online controller's fair primitive.
A failed retry uses the legal word zero and the program continues. -/
namespace MatchingPTAS.Resources.Serial

def legalRetry (a d w t : ℕ) (z : Fin t→Fin (2^w)) : WithGates Bool :=
  let x:=fromNat (w+1) a
  let y:=fromNat (w+1) d
  let fresh:=fun j=>fromNat w (z j).val
  let q:=retry x y t fresh
  match q.result with
  | some b=>⟨b,q.gates⟩
  | none=>let fallback:=below (zero (w+1)) x;⟨fallback.result,q.gates+fallback.gates⟩

theorem legal_retry {a d w : ℕ} (ha : a≤d) (hd : d≤2^w) (t : ℕ) (z : Fin t→Fin (2^w)) :
    (legalRetry a d w t z).result=(draw a d (2^w) t z).getD (decide (0<a)) ∧
    (legalRetry a d w t z).gates≤(t+1)*(2*(6*(w+1)+1)) := by
  let x:=fromNat (w+1) a
  let y:=fromNat (w+1) d
  let q:=retry x y t (fun j=>fromNat w (z j).val)
  have valid : a<2^(w+1):=by have u:=ha.trans hd;rw [pow_succ];have:=Nat.two_pow_pos w;omega
  obtain ⟨qa,cost⟩:=retry_draw a d w (ha.trans hd) hd t z
  change q.result=_ at qa
  change q.gates≤_ at cost
  obtain ⟨fb,extra⟩:=below_spec (zero (w+1)) x
  change (below (zero (w+1)) x).result=decide (val (zero (w+1))<val (fromNat (w+1) a)) at fb
  rw [val_zero,fromNat_val _ _ valid] at fb
  let ans : WithGates Bool := match q.result with
    | some b=>⟨b,q.gates⟩
    | none=>⟨(below (zero (w+1)) x).result,q.gates+(below (zero (w+1)) x).gates⟩
  change ans.result=_ ∧ ans.gates≤_
  rw [←qa]
  cases e:q.result with
  | none=>
    simp only [ans,e,Option.getD_none,extra]
    exact ⟨fb,by rw [Nat.succ_mul t];omega⟩
  | some b=>
    simp only [ans,e,Option.getD_some,true_and]
    rw [Nat.succ_mul t];omega

def fairPath {A : Type} {N t : ℕ} (s : CoinPlan A N) (bits : WordTape t) (visit : ℕ) : A :=
  match s with
  | .done x=>x
  | .request a d _ _ nx=>fairPath (nx (CoinPlan.fairAnswer a d t (bits visit (wordBits d)))) bits (visit+1)

def fairSerial {A : Type} {N t : ℕ} (s : CoinPlan A N) (bits : WordTape t) (visit spent : ℕ) :
    WithGates A :=
  match s with
  | .done x=>⟨x,spent⟩
  | .request a d _ _ nx=>
    let q:=legalRetry a d (wordBits d) t (bits visit (wordBits d))
    fairSerial (nx q.result) bits (visit+1) (spent+q.gates)

theorem fair_serial {A : Type} {N t : ℕ} (s : CoinPlan A N) (bits : WordTape t) (visit spent W : ℕ)
    (fit : s.widthBound W) :
    (fairSerial s bits visit spent).result=fairPath s bits visit ∧
    (fairSerial s bits visit spent).gates≤spent+N*((t+1)*(2*(6*(W+1)+1))) := by
  induction s generalizing visit spent with
  | done=>simp [fairSerial,fairPath]
  | @request N a d ha hd nx ih=>
    let w:=wordBits d
    let q:=legalRetry a d w t (bits visit w)
    obtain ⟨qb,cost⟩:=legal_retry ha (wordBounds d hd).1 t (bits visit w)
    change q.result=CoinPlan.fairAnswer a d t (bits visit w) at qb
    change q.gates≤(t+1)*(2*(6*(w+1)+1)) at cost
    obtain ⟨value,tail⟩:=ih q.result (visit+1) (spent+q.gates) (fit.2 q.result)
    have width : w≤W:=wordBits_le fit.1
    have node : q.gates≤(t+1)*(2*(6*(W+1)+1)):=cost.trans (by gcongr)
    constructor
    · exact value.trans (by rw [qb];rfl)
    · exact tail.trans ((Nat.add_le_add_right (Nat.add_le_add_left node spent) _).trans_eq (by ring))

end MatchingPTAS.Resources.Serial
