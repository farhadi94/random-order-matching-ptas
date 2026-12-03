import MatchingPTAS.WeightRouterStreamCost
import MatchingPTAS.WeightRouterEOFComplete
import MatchingPTAS.WeightRouterEOFTraffic
import MatchingPTAS.ResourceSerialPolynomials

/-! A fixed polynomial in the public input parameters bounds all routing
and final merging work, including the bit cost of scanning the tables. -/
namespace MatchingPTAS.WeightBlocks
open Resources.Serial Resources ReportArrays UnknownLength

def outerGateBound (b B n v : ℕ) :=
  let T:=b*(b+Nat.log b n+1)
  n^2*(42000*(routerScale b B n+1)^6+32*(T+b+1)^2*rowTransferBits B b n)+
    (terminalGates b B n v+trafficBound b n*transferWidth b B n v)

private theorem log_polynomial (b : ℕ) {f : ℕ→ℕ} (h : PolyCost f) :
    PolyCost (fun x=>Nat.log b (f x)) := by
  obtain ⟨p,hp⟩:=h
  exact ⟨p,fun x=>(Nat.log_le_self ..).trans (hp x)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem outer_gate_polynomial (b : ℕ) : PolyCost (fun x=>outerGateBound b x x x) := by
  have lb : PolyCost (Nat.log b):=log_polynomial b PolyCost.id
  have l2 : PolyCost (Nat.log 2):=log_polynomial 2 PolyCost.id
  have lT : PolyCost (fun x=>Nat.log 2 (b*(b+Nat.log b x+1))):=by apply log_polynomial;polycost
  have t : PolyCost (fun x=>b*(b+Nat.log b x+1)):=by polycost
  have w : PolyCost (fun x=>b+(Nat.log 2 (b^b)+1)+1+(1+(x+b)*b)):=by polycost
  have u : PolyCost (fun x=>1+x*((b+(Nat.log 2 (b^b)+1)+1+(1+(x+b)*b))+1)):=by polycost
  unfold outerGateBound terminalGates trafficBound transferWidth routerScale rowTransferBits slotBits indexBits offerGates
  simp only [power_width]
  polycost

theorem public_outer_time (b : ℕ) : ∃p : Polynomial ℕ,∀n B v z : ℕ,
    n≤z → B≤z → v≤z → outerGateBound b B n v≤p.eval z := by
  obtain ⟨p,h⟩:=outer_gate_polynomial b
  refine ⟨p,?_⟩
  intro n B v z ns bs vs
  apply le_trans _ (h z)
  have logb : Nat.log b n≤Nat.log b z:=Nat.log_mono_right ns
  have l2 : Nat.log 2 n≤Nat.log 2 z:=Nat.log_mono_right ns
  have sz:=Nat.log_mono_right (b:=2) (Nat.mul_le_mul_left b (Nat.add_le_add_right (Nat.add_le_add_left logb b) 1))
  unfold outerGateBound terminalGates trafficBound transferWidth routerScale rowTransferBits slotBits indexBits offerGates
  simp only [power_width]
  gcongr

theorem outer_stream_and_output {n b v : ℕ} (hn : 0<n) (hb : 1<b) (B : ℕ)
    (G : GraphInput n) (fit : ∀x∈G.records,recordBound B x)
    (xs : List (Record n)) (source : ∀x∈xs,x∈G.records) (count : xs.length≤n^2)
    (A : Labeled n) (matching : AlwaysMatching A) (u : Packet b n)
    (live : u∈(packets G b A).support) (a : ReportArrays u) (ids : n≤2^v) :
    (scanCharge b xs).2+(trafficScan b B xs).2+
      ((scanExponent a.keys).gates+a.preparationCost ids+(a.finishArrays ids).gates+
        a.trafficRows ids*transferWidth b B n v)≤outerGateBound b B n v := by
  have m:=router_stream_cost hb hn B xs (fun x h=>fit _ (source x h))
  have out:=(a.terminal_circuit hb hn B G fit A matching live ids).2.1
  have io:=a.table_bit_work hb hn B G A matching live ids
  exact Nat.add_le_add (m.trans (Nat.mul_le_mul_right _ count)) (Nat.add_le_add out io)

end MatchingPTAS.WeightBlocks
