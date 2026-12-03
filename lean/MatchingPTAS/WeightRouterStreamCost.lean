import MatchingPTAS.WeightRouterTotal
import MatchingPTAS.WeightRouterTraffic

/-! Charge whole-stream gate evaluations and full table reads and writes
on the same sequence of weight-directory updates. The parameter B is used
only by the meter to bound the number of bits per transfer. -/
namespace MatchingPTAS.WeightBlocks
open Resources WeightSparseBank

def trafficScan {n : ℕ} (b B : ℕ) (xs : List (Record n)) :=
  xs.foldl (fun s x=>(observe s.1 x,s.2+tableAccesses s.1.keys s.1.high x*rowTransferBits B b n))
    ((⟨0,[],0⟩ : RouterState b),0)

theorem stream_traffic {b n : ℕ} (hb : 1<b) (hn : 0<n) (B : ℕ)
    (xs : List (Record n)) (fit : ∀x∈xs,recordBound B x) :
    let T := b*(b+Nat.log b n+1)
    (trafficScan b B xs).1=routeInput b xs ∧
      (trafficScan b B xs).2≤xs.length*(32*(T+b+1)^2*rowTransferBits B b n) := by
  induction xs using List.reverseRecOn with
  | nil => simp [trafficScan,routeInput]
  | append_singleton xs x ih =>
    let s := trafficScan b B xs
    have old (y) (hy : y∈xs) := fit y (List.mem_append_left _ hy)
    obtain ⟨same,cost⟩:=ih old
    obtain ⟨high,keys,nodup,_⟩:=unknown_range_trace hb hn B xs old
    have eq : s.1=routeInput b xs:=same
    have next:=traffic_at_arrival hb hn B xs old x (fit x (by simp)) s.1.keys (eq ▸ nodup) (eq ▸ keys)
    have highEq : s.1.high=(shape (rules n b) xs).maximum := eq ▸ high
    change (trafficScan b B (xs++[x])).1=_ ∧ (trafficScan b B (xs++[x])).2≤_
    have st : trafficScan b B (xs++[x]) =
        (observe s.1 x,s.2+tableAccesses s.1.keys s.1.high x*rowTransferBits B b n) := by
      simp [trafficScan,s,List.foldl_append]
    rw [st]
    refine ⟨?_,?_⟩
    · simpa only [routeInput,List.foldl_append,List.foldl_cons,List.foldl_nil] using congrArg (fun z=>observe z x) eq
    · rw [highEq]
      simpa only [List.length_append,List.length_singleton,Nat.add_mul,Nat.one_mul] using Nat.add_le_add cost next

theorem router_stream_cost {b n : ℕ} (hb : 1<b) (hn : 0<n) (B : ℕ)
    (xs : List (Record n)) (fit : ∀x∈xs,recordBound B x) :
    let T := b*(b+Nat.log b n+1)
    let arithmetic := (scanCharge b xs).2
    let transfers := (trafficScan b B xs).2
    arithmetic+transfers ≤ xs.length*
      (42000*(routerScale b B n+1)^6 +32*(T+b+1)^2*rowTransferBits B b n) := by
  simpa only [Nat.mul_add] using Nat.add_le_add (stream_work hb hn B xs fit).2 (stream_traffic hb hn B xs fit).2

end MatchingPTAS.WeightBlocks
