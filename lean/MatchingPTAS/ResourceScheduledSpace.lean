import MatchingPTAS.ResourceTotalSpace
import MatchingPTAS.ResourceGeometricCopy
import MatchingPTAS.ResourceWorkBudget

/-! # Persistent bit bound for the prescribed bounded-weight implementation -/
namespace MatchingPTAS.Resources
variable {n k cap b B : ℕ}

/-- Includes the concrete integer table evaluator, public geometric
probabilities, physical quota machine, guarded sparse arrays, and weighted
EOF. B is only a property of the input labels. -/
theorem geometric_space (N w : ℕ) (groups : List (Fin k)) (code : CopyCode n k cap b)
    (g : Fin k→Geometry) (kern : Fin k→ScoreKernel)
    (root : Vector (Finset (Fin n)) b→Vector (Finset (Fin n)) k→Vector (Box (Record n) cap) k→
      Fin k→ℕ→List (Record n)→Fin n→Finset (Edge n)→Bool)
    (colors : PMF (Vector (Finset (Fin n)) b)) (A C K Λ : ℕ) (hn : 0<n) (hΛ : 0<Λ)
    (input : N<n^2+1) (ids : n≤2^Λ) (slots : groups.length≤k)
    (stages : ∀j∈groups,(g j).stages≤K*Λ) (mem : cap≤A*n*Λ^C) (precision : w≤A*Λ^2) :
    let M:=geometricCopy N w groups code g kern root colors
    let H:=k*(4*K+2)+3
    let Reach := {s : M.State // ∃xs : List (Record n), (∀r∈xs,recordBound B r) ∧ s∈(M.read M.start xs).support}
    ∃bits : ℕ, bits≤(40*(k+b+1)*(A+1)+3*(H+1)^2)*n*Λ^(C+2+2)*(B+Λ) ∧ Nonempty (Reach ↪ Fin (2^bits)) := by
  let ss := groups.flatMap (fun j=>groupPlan j (g j).stages (g j).initial (g j).inverseRate)
  let base:=k*(4*K+2)
  let q:=(base+3)*Λ
  have len0 := scheduled_bound groups (fun j=>(g j).stages) (fun j=>(g j).initial) (fun j=>(g j).inverseRate) (K*Λ) stages
  have len : ss.length≤q := by
    have h:=Nat.mul_le_mul_right (4*(K*Λ)+2) slots
    have h2 : 4*(K*Λ)+2≤(4*K+2)*Λ := by nlinarith
    have h3:=Nat.mul_le_mul_left k h2
    dsimp [ss] at *;dsimp [q,base];nlinarith
  have sz : N<2^q := by
    have ed:=Nat.pow_le_pow_left ids 2
    have exp : 2*Λ+1≤q := by dsimp [q];nlinarith
    have grow:=Nat.pow_le_pow_right (by decide : 0<2) exp
    rw [pow_succ,Nat.mul_comm 2 Λ,pow_mul] at grow
    have pos : 0<(2^Λ)^2 := by positivity
    nlinarith
  have qlen : ss.length≤2^q := len.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=q)))
  exact known_copy_resource ss N (configuredCode code g kern root) colors Λ A C 2 (base+3) Λ ids qlen sz
    hn hΛ le_rfl mem precision len le_rfl

end MatchingPTAS.Resources
