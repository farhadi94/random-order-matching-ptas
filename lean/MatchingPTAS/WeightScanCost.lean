import MatchingPTAS.WeightProgramCost
import MatchingPTAS.WeightHorizonStartupCost

/-! Each transition scans retained rows and the headers of all their
buffers. Charge this traversal once per input record, reusing its
temporary storage after each update. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial UnknownLength

theorem scan_program_cost {b : ℕ} (hb : 1<b) (L Z d : ℕ)
    (store fee readSpace readTime gather : Polynomial ℕ) :
    ∃space time : Polynomial ℕ,∀ n h B T m r len lookup scratch extra header : ℕ,0<n → len≤n*n →
      let v:=logBudget n h
      let S:=n*store.eval v
      let W:=fee.eval (n+v+1)
      let saved:=originalResident b B n S v T
      T ≤ Z*n*v^d → m ≤ Z*n*v^d → r ≤ L → lookup ≤ readTime.eval (n+B+v+1) → scratch ≤ n*readSpace.eval v →
      extra+header ≤ n*gather.eval v →
      max (saved+(13*B+5+2*v)+(originalPeak b B n S S v T+extra+header)) (saved+finishBits b B n v r m T scratch) ≤
        n*(B+v)*space.eval v ∧
      len*(inputWork B v+(originalArrival b B n W v T+extra))+finishWorkLimit b n B v r m T lookup ≤ time.eval (n+B+v+1) := by
  obtain ⟨s,t,budget⟩:=program_cost hb L Z d store fee readSpace readTime
  let p : Polynomial ℕ:=Polynomial.X^3*(Polynomial.C (gather.eval 1)*Polynomial.X^gather.natDegree)
  refine ⟨s+gather,t+p,?_⟩
  intro n h B T m r len lookup scratch extra header hn length v S W saved table rows rad read mem visits
  obtain ⟨peak,work⟩:=budget n h B T m r len lookup scratch hn length table rows rad read mem
  have pos : 0<v:=Nat.succ_pos _
  let x:=n+B+v+1
  have nv : n≤n*(B+v):=by simpa using Nat.mul_le_mul_left n (by omega : 1≤B+v)
  have storeExtra:=visits.trans (Nat.mul_le_mul_right _ nv)
  have nx : n≤x:=by dsimp [x];omega
  have vx : v≤x:=by dsimp [x];omega
  have width: gather.eval v≤gather.eval 1*x^gather.natDegree:=
    (polynomial_power gather v pos).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vx _))
  have scan : extra≤n*(gather.eval 1*x^gather.natDegree):=
    (Nat.le_add_right extra header).trans (visits.trans (Nat.mul_le_mul_left n width))
  have count:=Nat.mul_le_mul length scan
  have enlarged:=Nat.mul_le_mul_right (gather.eval 1*x^gather.natDegree) (Nat.pow_le_pow_left nx 3)
  have scanTime : len*extra≤p.eval x:=by
    simp only [p,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_pow]
    nlinarith only [count,enlarged]
  change max (saved+(13*B+5+2*v)+originalPeak b B n S S v T) (saved+finishBits b B n v r m T scratch) ≤ n*(B+v)*s.eval v at peak
  change len*(inputWork B v+originalArrival b B n W v T)+finishWorkLimit b n B v r m T lookup ≤ t.eval x at work
  constructor
  · rw [Polynomial.eval_add,Nat.mul_add]
    apply max_le
    · have h0:=(le_max_left ..).trans peak
      omega
    · exact ((le_max_right ..).trans peak).trans (Nat.le_add_right ..)
  · rw [Polynomial.eval_add]
    apply le_trans _ (Nat.add_le_add work scanTime)
    rw [←Nat.add_assoc (inputWork B v),Nat.mul_add]
    omega

end MatchingPTAS.WeightBlocks
