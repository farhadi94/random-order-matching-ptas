import MatchingPTAS.ResourceSerialConfiguredBill
import MatchingPTAS.ResourceSerialPolynomials

namespace MatchingPTAS.Resources.Serial
open Finset Polynomial

def rootMajor {k b} (r : TestRecipe k b) (R D l u x : ℕ) :=
  rootGates x x x R D l (callbackGates r x x x x D u x) x+
  (D+1)*(10*(x+D+2))+(16*(x+D+2)+1)

theorem root_major_poly {k b} (r : TestRecipe k b) (R D l u : ℕ) :
    PolyCost (rootMajor r R D l u) := by
  have pos:=position_polynomial (callback_polynomial r D u) D l
  change PolyCost (fun x=>rootMajor r R D l u x)
  simp only [rootMajor,rootGates];polycost

theorem grid_budget_mono {k c a u D x} (hc:c≤x) (ha:a≤x) (t : ℕ) :
    gridBudget k c a u D t≤gridBudget k x x u D t:=by
  induction t with
  | zero=>rfl
  | succ t ih=>simp only [gridBudget,termCost];gcongr

theorem root_major_bound {k b} (r : TestRecipe k b) (R D l u n cap v B z w x : ℕ)
    (hn:n≤x) (hc:cap≤x) (hv:v≤x) (hw:B≤x) (hz:z≤x) (h:w≤x) :
    rootGates n cap v R D l (callbackGates r n cap v B D u z) w+
      (D+1)*(10*(w+D+2))+(16*(w+D+2)+1)≤rootMajor r R D l u x:=by
  have sc : callbackGates r n cap v B D u z≤callbackGates r x x x x D u x:=by
    have gd:=grid_budget_mono (k:=k) (u:=u) (D:=D) hc hv r.iterations
    simp only [callbackGates,degreeGates,oldCost,seedEdgeCost,maskGates,freeGates];gcongr
  simp only [rootMajor,rootGates,positionGates,termGates];gcongr

theorem PolyCost.finite {α : Type} [DecidableEq α] (s : Finset α) (f : α→ℕ→ℕ)
    (valid : ∀a∈s,PolyCost (f a)) : PolyCost (fun x=>∑j∈s,f j x) := by
  induction s using Finset.induction_on with
  | empty=>simpa using PolyCost.fixed 0
  | @insert a s fresh ih=>
    have u:=valid a (mem_insert_self ..)
    have q:=ih (fun j hj=>valid j (mem_insert_of_mem hj))
    simpa only [sum_insert fresh] using u.sum q

theorem all_roots_polynomial {k b jcount} (r : Fin jcount→TestRecipe k b) (R D : Fin jcount→ℕ) (l u : ℕ) :
    ∃P : Polynomial ℕ,∀n cap v B z w x, n≤x→cap≤x→v≤x→B≤x→z≤x→w≤x→
      (univ.sup fun j=>rootGates n cap v (R j) (D j) l (callbackGates (r j) n cap v B (D j) u z) w+
        (D j+1)*(10*(w+D j+2))+(16*(w+D j+2)+1))≤P.eval x := by
  let f:=fun j x=>rootMajor (r j) (R j) (D j) l u x
  obtain ⟨p,pf⟩:=PolyCost.finite univ f (fun j _=>root_major_poly ..)
  refine ⟨p,?_⟩
  intro n cap v B z w x hn hc hv hb hz hw
  apply le_trans _ (pf x)
  apply Finset.sup_le;intro j hj
  have cmp:=root_major_bound (r j) (R j) (D j) l u n cap v B z w x hn hc hv hb hz hw
  exact cmp.trans (single_le_sum (f:=fun j=>f j x) (fun _ _=>Nat.zero_le _) hj)

end MatchingPTAS.Resources.Serial
