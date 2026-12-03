import MatchingPTAS.WeightRouterRun
import MatchingPTAS.WeightRouterEnvelope
import MatchingPTAS.WeightRouterWorkspace
import MatchingPTAS.WeightRouterScratch

namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightSparseBank Finset UnknownLength
variable {n b : ℕ}

def routerScale (b B n : ℕ) := b+B+1+indexBits n+Nat.log b n

theorem outer_update_cost (hb : 1<b) (hn : 0<n) (B:ℕ) (q : List (Record n)) (x : Record n)
    (fit:∀y∈q,recordBound B y) (fitX:recordBound B x) (states : List (Key b×A))
    (old : (states.map Prod.fst).toFinset=(shape (rules n b) q).keys) (once:(states.map Prod.fst).Nodup) :
    let u:=serialUpdate b (states.map Prod.fst) (shape (rules n b) q).maximum x
    let dispatch:=appointments states u.result.forwarded u.result.keys
    u.gates+dispatch.gates≤40000*(routerScale b B n+1)^6 := by
  intro u dispatch
  have step:=router_step_work hb hn B q fit x fitX (states.map Prod.fst) once old
  have called:=dispatch_work hb hn B q fit x fitX states old once
  let L:=routerScale b B n
  have bounded:=routing_envelope (L:=L) (B:=B) (b:=b) (v:=indexBits n)
    (by dsimp [L,routerScale];omega) (by dsimp [L,routerScale];omega)
    (by dsimp [L,routerScale];omega) (Nat.log b n) (by dsimp [L,routerScale];omega)
  exact (Nat.add_le_add step called).trans (bounded.trans (routing_polynomial_degree L))

end MatchingPTAS.WeightBlocks
