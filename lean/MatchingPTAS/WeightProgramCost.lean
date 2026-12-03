import MatchingPTAS.WeightCompleteCost
import MatchingPTAS.WeightPhysicalOverhead
import MatchingPTAS.WeightRouterPhysicalFinish

/-! Add the actual directory reads, index arithmetic, and horizon reader
to the per-order costs. The same public polynomials cover all input orders. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial ReportArrays UnknownLength

theorem program_cost {b : ℕ} (hb : 1<b) (L Z d : ℕ) (store fee readSpace readTime : Polynomial ℕ) :
    ∃space time : Polynomial ℕ,∀ n h B T m r len lookup scratch : ℕ,0<n → len≤n*n →
      let v:=logBudget n h
      let S:=n*store.eval v
      let W:=fee.eval (n+v+1)
      let saved:=originalResident b B n S v T
      T ≤ Z*n*v^d → m ≤ Z*n*v^d → r ≤ L → lookup ≤ readTime.eval (n+B+v+1) → scratch ≤ n*readSpace.eval v →
      max (saved+(13*B+5+2*v)+originalPeak b B n S S v T) (saved+finishBits b B n v r m T scratch) ≤
        n*(B+v)*space.eval v ∧
      len*(inputWork B v+originalArrival b B n W v T)+finishWorkLimit b n B v r m T lookup ≤ time.eval (n+B+v+1) := by
  obtain ⟨p,q,base⟩:=complete_cost hb L Z d store fee
  obtain ⟨a,addresses⟩:=list_address_overhead L Z d
  obtain ⟨u,directory⟩:=directory_read_overhead b readTime
  refine ⟨p+p+a+readSpace,q+q+u,?_⟩
  intro n h B T m r len lookup scratch hn count v S W saved table rows radius queries scratchBound
  obtain ⟨area,ticks⟩:=base n h B T m r len hn count table rows radius
  let pool:=jointBits b B n h v r m+64*(1+n*(B+2))+64
  let held:=saved+(13*B+5+2*v)+originalPeak b B n S S v T
  change max held (saved+pool)≤n*(B+v)*p.eval v at area
  let total:=n*(B+v)*p.eval v
  have heldBound : held≤total:=(le_max_left ..).trans area
  have poolBound : saved+pool≤total:=(le_max_right ..).trans area
  have labels : attributeStored v B T≤saved:=by dsimp only [saved,originalResident];omega
  have mem:=public_probe_bits (n:=n) (v:=v) (W:=b^b) (m:=m) (le_refl r) (le_refl m)
  have walk:=addresses n v m r hn radius rows
  have low : outerBitsLimit b B n 0 v ≤ outerBitsLimit b B n h v:=by
    dsimp only [outerBitsLimit,logBudget];gcongr <;> omega
  have forest : finishBits b B n v r m T scratch≤pool+n*a.eval v+saved+n*readSpace.eval v:=by
    dsimp only [finishBits,listScratchBits,pool,jointBits]
    omega
  have positive : 1≤B+v:=by have vv : 0<v:=Nat.succ_pos _;omega
  have stretch (f : Polynomial ℕ) : n*f.eval v ≤ n*(B+v)*f.eval v:=
    Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left n positive)
  constructor
  · simp only [Polynomial.eval_add]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
    change max held (saved+finishBits b B n v r m T scratch)≤total+total+n*(B+v)*a.eval v+n*(B+v)*readSpace.eval v
    apply max_le
    · omega
    · have spare : saved ≤ total:=by omega
      have aa:=stretch a
      have ss:=stretch readSpace
      omega
  · let x:=n+B+v+1
    let k:=routedLimit b n*arrayReturnWork n (b^b) v r m+outerWorkLimit b B n v+
      trueComparisonWork b n B v T+trueTableTraffic b n B v T
    let arrival:=len*(inputWork B v+originalArrival b B n W v T)
    change arrival+k ≤ q.eval x at ticks
    have transfer : trafficBound b n*transferWidth b B n v ≤ outerWorkLimit b B n v:=by unfold outerWorkLimit;omega
    have more : trafficBound b n*transferWidth b B n v ≤ k:=by dsimp only [k];omega
    have read : reportReadBound b n B lookup ≤ u.eval x:=directory n B v lookup queries
    have split : finishWorkLimit b n B v r m T lookup=reportReadBound b n B lookup+k+trafficBound b n*transferWidth b B n v:=by
      dsimp only [finishWorkLimit,k];omega
    change arrival+finishWorkLimit b n B v r m T lookup≤(q+q+u).eval x
    rw [split];simp only [Polynomial.eval_add];omega

end MatchingPTAS.WeightBlocks
