import MatchingPTAS.UnknownLengthMachine
import MatchingPTAS.CausalFixedProgram
import MatchingPTAS.CausalGuardedProgram

/-! A uniform width and capacity for the fixed program. Its success analysis
can use the structural guard. All executions use the bounded numerical frame
when the implemented algorithm is run. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources PriceRound OuterCut Finset

theorem TuningInput.guard_success {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ) :
    ∃Q : ℕ,∀ {n : ℕ} (hn : 0<n) (h : ℕ) (G : GraphInput n)
      (unit : Record n→ℕ) (ε : ℝ),
    let a:=t.program I n scoreDen
    let cap:=t.capacity I n
    let width:=Q*(logBudget n h)^2
    (a.run (cap:=cap) G.records.card width unit).successProbability G ε=
      (a.runGuard (cap:=cap) G.records.card unit shapeGuard).successProbability G ε := by
  obtain ⟨Q,law⟩:=t.guard_law I
  refine ⟨Q,?_⟩
  intro n hn h G unit ε a cap width
  apply congrArg (fun p : PMF (Finset (Edge n))=>p.toOuterMeasure {M|G.good ε M})
  unfold OnePass.output
  rw [←PMF.bindOnSupport_eq_bind,←PMF.bindOnSupport_eq_bind]
  congr 1
  funext xs pos
  have perm:=(G.uniformOrder_support xs).mp pos
  have size : xs.length=G.records.card := by simpa using perm.length_eq
  have total : G.records.card≤n^2 := by
    rw [UnknownLength.records_card]
    simpa only [pow_two] using UnknownLength.edge_count_cap G
  have lim : xs.length≤n^2 := size ▸ total
  rw [←size]
  exact law hn h xs lim unit

end MatchingPTAS.CausalCall
