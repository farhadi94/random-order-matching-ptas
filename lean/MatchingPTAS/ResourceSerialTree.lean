import MatchingPTAS.ResourceSerialCoins
/-! # Pathwise Boolean-gate and random-bit costs for the whole physical coin tree
The unused branch and the later retries after acceptance are never evaluated.
The tape argument names fresh bits at the actual visit, not an eager table. -/
namespace MatchingPTAS.Resources.Serial

abbrev WordTape (t : ℕ) := (visit width : ℕ) → Fin t → Fin (2^width)

def tapeResult {A : Type*} {N t : ℕ} (s : CoinPlan A N) (tape : WordTape t) (visit : ℕ) : Option A :=
  match s with
  | .done x=>some x
  | .request a d _ _ next=>
    let w:=wordBits d
    match draw a d (2^w) t (tape visit w) with
    | none=>none
    | some z=>tapeResult (next z) tape (visit+1)

def serialTree {A : Type*} {N t : ℕ} (s : CoinPlan A N) (tape : WordTape t) (visit spent : ℕ) : Option A × ℕ :=
  match s with
  | .done x=>(some x,spent)
  | .request a d _ _ next=>
    let w:=wordBits d
    let q:=retry (fromNat (w+1) a) (fromNat (w+1) d) t (fun i=>fromNat w ((tape visit w) i).val)
    match q.result with
    | none=>(none,spent+q.gates)
    | some z=>serialTree (next z) tape (visit+1) (spent+q.gates)

theorem serial_tree_cost {A : Type*} {N t : ℕ} (s : CoinPlan A N) (tape : WordTape t)
    (visit spent W : ℕ) (size : s.widthBound W) :
    (serialTree s tape visit spent).1=tapeResult s tape visit ∧
    (serialTree s tape visit spent).2≤spent+N*(t*(2*(6*(W+1)+1))) := by
  induction s generalizing visit spent with
  | done x=>simp [serialTree,tapeResult]
  | @request N a d ha hd next ih=>
    let w:=wordBits d
    let q:=retry (fromNat (w+1) a) (fromNat (w+1) d) t (fun i=>fromNat w ((tape visit w) i).val)
    have lim:=wordBounds d hd
    obtain ⟨v,c⟩:=retry_draw a d w (ha.trans lim.1) lim.1 t (tape visit w)
    change q.result=_ at v
    change q.gates≤t*(2*(6*(w+1)+1)) at c
    have short : w≤W:=wordBits_le size.1
    have cost : q.gates≤t*(2*(6*(W+1)+1)):=c.trans (Nat.mul_le_mul_left _ (by omega))
    simp only [serialTree,tapeResult]
    change (match q.result with | none=>(none,spent+q.gates) | some b=>serialTree (next b) tape (visit+1) (spent+q.gates)).1=
      (match draw a d (2^w) t (tape visit w) with | none=>none | some b=>tapeResult (next b) tape (visit+1)) ∧
      (match q.result with | none=>(none,spent+q.gates) | some b=>serialTree (next b) tape (visit+1) (spent+q.gates)).2≤_
    rw [←v]
    cases e:q.result with
    | none=>
      refine ⟨rfl,?_⟩
      change spent+q.gates≤_
      nlinarith only [cost]
    | some z=>
      obtain ⟨val,bound⟩:=ih z (visit+1) (spent+q.gates) (size.2 z)
      refine ⟨val,bound.trans ?_⟩
      calc
        _≤spent+(t*(2*(6*(W+1)+1)))+N*(t*(2*(6*(W+1)+1))):=Nat.add_le_add_right (Nat.add_le_add_left cost spent) _
        _=_:=by ring

end MatchingPTAS.Resources.Serial
