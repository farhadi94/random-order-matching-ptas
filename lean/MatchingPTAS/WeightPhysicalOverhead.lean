import MatchingPTAS.WeightSearchPolynomial
import MatchingPTAS.WeightRouterOriginalExecution
import MatchingPTAS.ResourceSerialPolynomials

/-! Scanning the key directory and addressing the local search arrays have
fixed polynomial costs. Only the local arrays scale with the vertex count. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial

theorem directory_read_overhead (b : ℕ) (q : Polynomial ℕ) :
    ∃p : Polynomial ℕ,∀ n B v work : ℕ, work ≤ q.eval (n+B+v+1) →
      let T:=routedLimit b n
      T*(T*(3*b+3*(B+2*b+2)+5)+work) ≤ p.eval (n+B+v+1) := by
  have qp : PolyCost (fun x => q.eval x):=⟨q,fun _=>le_rfl⟩
  obtain ⟨p,all⟩ : PolyCost (fun x=>b*(b+x+1)*(b*(b+x+1)*(3*b+3*(x+2*b+2)+5)+q.eval x)):=by polycost
  refine ⟨p,?_⟩
  intro n B v work bound T
  let x:=n+B+v+1
  have logs : Nat.log b n ≤ x:=(Nat.log_le_self b n).trans (by dsimp [x];omega)
  have terms : T ≤ b*(b+x+1):=by dsimp only [T,routedLimit];gcongr
  have width : B ≤ x:=by dsimp [x];omega
  exact (show T*(T*(3*b+3*(B+2*b+2)+5)+work) ≤ b*(b+x+1)*(b*(b+x+1)*(3*b+3*(x+2*b+2)+5)+q.eval x) by gcongr).trans (all x)

theorem list_address_overhead (L Z d : ℕ) :
    ∃p : Polynomial ℕ,∀ n v m r : ℕ,0<n → r ≤ L → m ≤ Z*n*v^d →
      localCursorWork r+vertexAddressWork n v r+m*(6*v)+(r*(3*v)+r^2*(6*v)+3)+
        6*(2*v+1)*(n+m+r^2+1) ≤ n*p.eval v := by
  let F:=fun x=>
    localCursorWork L+addressWork x L+L*(3*x)+(Z*x^d)*(6*x)+(L*(3*x)+L^2*(6*x)+3)+
    6*(2*x+1)*(1+Z*x^d+L^2+1)
  obtain ⟨p,all⟩ : PolyCost F:=by
    dsimp only [F,addressWork,navigationWidth]
    polycost
  refine ⟨p,?_⟩
  intro n v m r hn rad amount
  have rows : m ≤ n*(Z*v^d):=by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using amount
  have cursor : localCursorWork r ≤ localCursorWork L:=by
    dsimp only [localCursorWork,Resources.Serial.cursorWork];gcongr <;> decide
  have address : addressWork v r ≤ addressWork v L:=by dsimp only [addressWork,navigationWidth];gcongr
  have common (a : ℕ) : a ≤ n*a:=by simpa only [Nat.one_mul] using Nat.mul_le_mul_right a hn
  have rectangle : n+m+r^2+1 ≤ n*(1+Z*v^d+L^2+1):=by
    have sq:=Nat.pow_le_pow_left rad 2
    nlinarith only [rows,sq,common (L^2),hn]
  have terms : r*(3*v)+r^2*(6*v)+3 ≤ L*(3*v)+L^2*(6*v)+3:=by gcongr
  have visit : n*(r*(3*v)) ≤ n*(L*(3*v)):=by gcongr
  have scan:=Nat.mul_le_mul_left (6*(2*v+1)) rectangle
  have labels:=Nat.mul_le_mul_right (6*v) rows
  apply le_trans _ (Nat.mul_le_mul_left n (all v))
  simp only [F,vertexAddressWork]
  nlinarith only [cursor.trans (common _),address.trans (common _),terms.trans (common _),visit,scan,labels]

end MatchingPTAS.WeightBlocks
