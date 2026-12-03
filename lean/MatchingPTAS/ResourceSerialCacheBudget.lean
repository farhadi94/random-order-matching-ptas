import MatchingPTAS.ResourceSerialMeteredModel
import MatchingPTAS.ResourceSerialMenuTime

namespace MatchingPTAS.Resources.Serial
open CausalCall Finset

theorem cache_cost {k} (D : Fin k→ℕ) :
    ∃P:Polynomial ℕ,∀cap v x,cap≤x→v≤x→
    (univ.sup fun j=>(D j+1)*((cap+1)^D j*lookupBudget (D j) v))≤P.eval x:=by
  let f:=fun (j:Fin k) (x:ℕ)=>(D j+1)*((x+1)^D j*lookupBudget (D j) x)
  obtain ⟨P,poly⟩:=PolyCost.finite univ f (fun j _=>by
    change PolyCost (fun x=>(D j+1)*((x+1)^D j*lookupBudget (D j) x));unfold lookupBudget;polycost)
  refine ⟨P,?_⟩;intro cap v x c a
  apply le_trans _ (poly x);apply Finset.sup_le;intro j _
  have h:(D j+1)*((cap+1)^D j*lookupBudget (D j) v)≤f j x:=by unfold f lookupBudget;gcongr
  exact h.trans (single_le_sum (f:=fun j=>f j x) (fun _ _=>Nat.zero_le _) (mem_univ j))

end MatchingPTAS.Resources.Serial
