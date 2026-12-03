import MatchingPTAS.ResourceFairPaidPath
import MatchingPTAS.ResourceFairKernel

/-! A random sequence of the tickets actually requested. The completed
tape is a probability-space witness. The implementation only needs the
current request, whose words are conditionally uniform. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {t d : ℕ} {A B : Type} {N : ℕ}

def setTicket (tail : WordTape t) (i u : ℕ) (row : Fin t→Fin (2^u)) : WordTape t :=
  fun j v=>if j=i then (if e:u=v then e ▸ row else fun _=>0) else tail j v

theorem fair_agrees (x : CoinPlan A N) (u v : WordTape t) (i : ℕ)
    (eq : ∀j,i≤j→∀width,u j width=v j width) : fairPath x u i=fairPath x v i:=by
  induction x generalizing i with
  | done=>rfl
  | request a d ha hd nx ih=>
    simp only [fairPath,eq i le_rfl]
    apply ih
    intro j hj w;exact eq j (by omega) w

def actualTickets (t : ℕ) {N} (x : CoinPlan A N) (i : ℕ) : PMF (WordTape t) :=
  match x with
  | .done _=>.pure (fun _ _ _=>0)
  | .request a d _ _ nx=>
    let u:=wordBits d
    (independentFields (fun _ : Fin t=>PMF.uniformOfFintype (Fin (2^u)))).bind
      (fun z=>(actualTickets t (nx (CoinPlan.fairAnswer a d t z)) (i+1)).map (fun tail=>setTicket tail i u z))

theorem actual_ticket_law (t : ℕ) (x : CoinPlan A N) (i : ℕ) :
    (actualTickets t x i).map (fun words=>fairPath x words i)=x.fairLaw t:=by
  induction x generalizing i with
  | done=>simp [actualTickets,fairPath,CoinPlan.fairLaw,PMF.pure_map]
  | request a d ha hd nx ih=>
    simp only [actualTickets,PMF.map_bind,CoinPlan.fairLaw]
    apply congrArg (PMF.bind _);funext z
    rw [PMF.map_comp,←ih _ (i+1)]
    apply congrArg (fun f=>PMF.map f (actualTickets t (nx (CoinPlan.fairAnswer a d t z)) (i+1)))
    funext tail
    simp only [Function.comp_apply,fairPath]
    have here : setTicket tail i (wordBits d) z i (wordBits d)=z:=by simp [setTicket]
    rw [here]
    apply fair_agrees
    intro j hj width
    simp [setTicket,show j≠i by omega]

end MatchingPTAS.Resources.Serial
