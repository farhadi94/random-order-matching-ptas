import MatchingPTAS.WeightRouterCost
import MatchingPTAS.WeightRouterAddressWork
import MatchingPTAS.WeightRouterTrajectory

/-! The input precision is only an analysis parameter. The amount charged
at an arrival is computed from the current prefix, the current original
record, and finite lists of active block identifiers. -/
namespace MatchingPTAS.WeightBlocks
open Resources Resources.Serial WeightSparseBank Finset
variable {n b : ℕ}

def arrivalWork (states : List (Key b×A)) (m : ℚ) (x : Record n) : ℕ :=
  let old:=states.map Prod.fst
  let u:=serialUpdate b old m x
  let hits:=(makeHitKeys b x).result
  let count:=(classCount b x).result
  let a:=rowBits x
  let signed:=((List.finRange b).map (fun i=>(signedFromBias (offsetWords b a i count).result.2 (a+b)).gates)).sum
  let retire:=((old++hits).map (fun k=>(signedExponent k b).gates)).sum
  let round:=(hits.map (fun k=>(signedExponent k 0).gates)).sum
  u.gates+(appointments states u.result.forwarded u.result.keys).gates+(signed+retire+round)

theorem address_polynomial (b B n : ℕ) :
    addressCost B b (b*(b+Nat.log b n+1)) ≤ 2000*(routerScale b B n+1)^4 := by
  let L:=routerScale b B n
  have hb:b≤L:=by dsimp [L,routerScale];omega
  have hd:Nat.log b n≤L:=by dsimp [L,routerScale];omega
  have hB:B≤L:=by dsimp [L,routerScale];omega
  have outer : addressCost B b (b*(b+Nat.log b n+1))≤addressCost L L (L*(L+L+1)):=by
    simp only [addressCost,signedAddressGates,offsetWidth]
    gcongr
  apply outer.trans
  change addressCost L L (L*(L+L+1))≤2000*(L+1)^4
  simp only [addressCost,signedAddressGates,offsetWidth]
  nlinarith only [Nat.zero_le (L^4),Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]

theorem arrival_work (hb:1<b) (hn:0<n) (B:ℕ) (q:List (Record n)) (fit:∀y∈q,recordBound B y)
    (x:Record n) (fitX:recordBound B x) (states:List (Key b×A))
    (keys:(states.map Prod.fst).toFinset=(shape (rules n b) q).keys) (once:(states.map Prod.fst).Nodup) :
    arrivalWork states (shape (rules n b) q).maximum x ≤ 42000*(routerScale b B n+1)^6 := by
  have h:=make_hit_keys b hb x
  have ad:=signed_update_work hb hn B q fit x fitX (states.map Prod.fst) once keys (makeHitKeys b x).result h.2.1
    (fun k hk=>h.1 ▸ List.mem_toFinset.mpr hk)
  have route:=outer_update_cost hb hn B q x fit fitX states keys once
  have a:=ad.trans (address_polynomial b B n)
  have d:(routerScale b B n+1)^4≤(routerScale b B n+1)^6:=Nat.pow_le_pow_right (by omega) (by decide)
  exact (Nat.add_le_add route (a.trans (Nat.mul_le_mul_left _ d))).trans (by ring_nf;omega)

def scanCharge (b : ℕ) (q : List (Record n)) := q.foldl (fun s x=>
    let states:=s.1.keys.map (fun k=>(k,()))
    (observe s.1 x,s.2+arrivalWork states s.1.high x))
  ((⟨0,[],0⟩ : RouterState b),0)

theorem stream_work (hb:1<b) (hn:0<n) (B:ℕ) (q:List (Record n)) (fit:∀x∈q,recordBound B x) :
    (scanCharge b q).1=routeInput b q ∧ (scanCharge b q).2≤q.length*(42000*(routerScale b B n+1)^6) := by
  induction q using List.reverseRecOn with
  | nil=>simp [scanCharge,routeInput]
  | append_singleton q x ih=>
    let s:=scanCharge b q
    let rows:=s.1.keys.map (fun k=>(k,()))
    let L:=routeInput b q
    have qfit (y) (hy:y∈q):recordBound B y:=fit y (List.mem_append_left _ hy)
    obtain ⟨same,spent⟩:=ih qfit
    have rel:s.1=L:=same
    have info:=unknown_range_trace hb hn B q qfit
    have ids:rows.map Prod.fst=L.keys:=by simp [rows,rel,Function.comp_def]
    have cost:=arrival_work hb hn B q qfit x (fit x (by simp)) rows (ids ▸ info.2.1) (ids ▸ info.2.2.1)
    have maxeq:s.1.high=(shape (rules n b) q).maximum:=rel ▸ info.1
    have endpos:scanCharge b (q++[x])=(observe s.1 x,s.2+arrivalWork rows s.1.high x):=by
      simp [scanCharge,List.foldl_append,s,rows]
    have finish:routeInput b (q++[x])=observe L x:=by simp [routeInput,List.foldl_append,L]
    rw [endpos,finish]
    refine ⟨congrArg (fun z=>observe z x) rel,?_⟩
    change s.2+arrivalWork rows s.1.high x≤_
    rw [maxeq]
    simpa only [List.length_append,List.length_singleton,Nat.add_mul,Nat.one_mul] using Nat.add_le_add spent cost

end MatchingPTAS.WeightBlocks
