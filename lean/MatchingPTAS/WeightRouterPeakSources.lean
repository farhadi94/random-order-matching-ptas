import MatchingPTAS.WeightRouterScannedPath
import MatchingPTAS.WeightRouterResidentPlan
import MatchingPTAS.WeightPublicParameters
import MatchingPTAS.WeightOuterPolynomial

/- WeightRouterGatherPolynomial -/

/-! Visiting all source arrays of all paused copies adds a polynomial
overhead in the logarithmic parameters per retained original edge. -/
namespace MatchingPTAS.CausalCall
open WeightBlocks Resources Resources.Serial UnknownLength

theorem public_gather_cost {b:ℕ} {τ:ℚ} (t:TuningInput (b^b) τ) (hb:20≤b) (I Z d:ℕ) :
    ∃p:Polynomial ℕ,∀n h Q cut s e tries,0<n →
    let Λ:=logBudget n h
    let r:=fairResidentPlan t hb I n h Q cut s e tries
    let sc:=fairResidentScan t hb I n h Q cut s e tries
    let m:=routedLimit b n*r.limit
    m≤Z*n*Λ^d →
    gatherLimit b n Λ sc.headers m+gatherUnit b Λ≤n*p.eval Λ:=by
  let k:=(t.program I 0 scoreDen).K
  let base:1<b:=by omega
  obtain ⟨J,params⟩:=public_parameters b base
  let heads:=fun x:ℕ=>1+J*x*(2*k+2)
  let keys:=fun x:ℕ=>b*(b+x+1)
  let F:=fun x:ℕ=>(keys x+keys x*heads x+1)*(8*(keys x*(heads x+1)+1+x+indexBits (b^b)+1))+
    (Z*x^d+1)*gatherUnit b x
  have poly:PolyCost F:=by dsimp [F,keys,heads,gatherUnit];polycost
  obtain ⟨p,limit⟩:=poly
  refine ⟨p,?_⟩
  intro n h Q cut s e tries hn Λ r sc m small
  have jj:=(params n h hn).2.2.2.2.1
  have log:Nat.log b n≤Λ:=by
    have le:=Nat.log_anti_left (n:=n) (by decide : 1<2) base
    dsimp [Λ,logBudget];omega
  have key:routedLimit b n≤keys Λ:=by dsimp [routedLimit,keys];gcongr
  have head:sc.headers≤heads Λ:=by
    apply (fair_scan_headers t hb I n h Q cut s e tries).trans
    dsimp [heads];gcongr
    change max 2 (2*k+1)≤2*k+2;omega
  have width:indexBits (routedLimit b n*(sc.headers+1))≤keys Λ*(heads Λ+1)+1:=by
    dsimp [indexBits];apply Nat.succ_le_succ
    exact (Nat.log_le_self ..).trans (Nat.mul_le_mul key (Nat.succ_le_succ head))
  have rows:m≤n*(Z*Λ^d):=small.trans_eq (by ring)
  let address:=(keys Λ+keys Λ*heads Λ+1)*(8*(keys Λ*(heads Λ+1)+1+Λ+indexBits (b^b)+1))
  have before: (routedLimit b n+routedLimit b n*sc.headers+1)*headerUnit b n Λ sc.headers≤address:=by
    dsimp only [address,headerUnit];gcongr
  have liftAddress:address≤n*address:=by simpa using Nat.mul_le_mul_right address (show 1≤n from hn)
  have unit:gatherUnit b Λ≤n*gatherUnit b Λ:=by simpa using Nat.mul_le_mul_right (gatherUnit b Λ) (show 1≤n from hn)
  have copy:=Nat.mul_le_mul_right (gatherUnit b Λ) rows
  apply le_trans _ (Nat.mul_le_mul_left n (limit Λ))
  change _≤n*(address+(Z*Λ^d+1)*gatherUnit b Λ)
  dsimp only [gatherLimit]
  nlinarith only [before.trans liftAddress,copy,unit]

end MatchingPTAS.CausalCall
