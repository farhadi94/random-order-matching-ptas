import MatchingPTAS.WeightRouterEOFBuffers

/-! Row traffic is in addition to the Boolean arithmetic charge. These
bounds allow complete (unaccelerated) scans of the directory and of
the offer cache, and charge both reads and writes of an insertion-sort
key shift. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks.ReportArrays
open Finset Resources Resources.Serial
variable {n b v : ℕ} {u:Packet b n} (a:ReportArrays u)

def trafficRows (ids:n≤2^v) :=
  let k:=a.keys.length
  let r:=a.reports.length
  let sorted:=fun i:Fin b=>(sortKeys a.keys i).length
  let tags:=fun i:Fin b=>(a.tags i).length
  let base:=k + (k*(k+1)+2*r)
  let one:=fun i=>k+2*(sorted i+1)^2+sorted i*(k+1)+tags i*(n+4)
  let score:=2*((n+1)*(r+2)+2)
  2*(base+((univ : Finset (Fin b)).toList.map one).sum+(a.candidateRows ids).length*score)

def trafficBound (b n:ℕ) :=
  let T:=b*(b+Nat.log b n+1)
  let M:=T*n
  2*(T+(T*(T+1)+2*M)+b*(T+2*(T+1)^2+T*(T+1)+M*(n+4))+(b+1)*(2*((n+1)*(M+2)+2)))

theorem assembly_traffic (hb:1<b) (hn:0<n) (G:GraphInput n) (A:Labeled n) (matching:AlwaysMatching A)
    (seen:u∈(packets G b A).support) (ids:n≤2^v) :
    a.trafficRows ids ≤ trafficBound b n := by
  let T:=b*(b+Nat.log b n+1)
  let M:=T*n
  have cap:u.keys.card≤T:=packet_keys G A u seen ▸ live_count G hn hb
  have k:a.keys.length≤T:=(List.toFinset_card_of_nodup a.unique) ▸ (a.keyset ▸ cap)
  have m:a.reports.length≤M:=a.reports_length ▸ all_return_sizes A matching G u seen hn hb
  let one:=fun i:Fin b=>a.keys.length+2*((sortKeys a.keys i).length+1)^2+
    (sortKeys a.keys i).length*(a.keys.length+1)+(a.tags i).length*(n+4)
  have per (i:Fin b):one i≤T+2*(T+1)^2+T*(T+1)+M*(n+4):=by
    have s:(sortKeys a.keys i).length≤T:=by
      rw [(a.sort_key_perm i).length_eq,length_toList];exact (card_le_card (filter_subset _ _)).trans cap
    have t: (a.tags i).length≤M:=(a.tag_length i).trans m
    dsimp [one];gcongr
  have all:=List.sum_le_card_nsmul ((univ : Finset (Fin b)).toList.map one) (T+2*(T+1)^2+T*(T+1)+M*(n+4)) (by
    intro z hz;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hz;exact per i)
  have points:((univ : Finset (Fin b)).toList.map one).sum≤b*(T+2*(T+1)^2+T*(T+1)+M*(n+4)):=by simpa using all
  have cnt:(a.candidateRows ids).length=b+1:=by simp [candidateRows]
  dsimp only [trafficRows,trafficBound]
  change 2*(_+((univ:Finset (Fin b)).toList.map one).sum+(a.candidateRows ids).length*_)≤2*(T+(T*(T+1)+2*M)+_+_)
  rw [cnt]
  gcongr

def transferWidth (b B n v:ℕ) :=
  let T:=b*(b+Nat.log b n+1)
  let w:=b+indexBits (b^b)+1+powerWidth b (B+b)
  (v+v)+(w+w)+(b+B+B+b)+(indexBits T)+8

theorem transfer_fits (hb:1<b) (B:ℕ) (G:GraphInput n) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (seen:u∈(packets G b A).support) (v:ℕ) :
    (v+v+2*a.outputWidth+1≤transferWidth b B n v) ∧
    (slotBits B b+indexBits (b*(b+Nat.log b n+1))+1≤transferWidth b B n v) := by
  let w:=b+indexBits (b^b)+1+powerWidth b (B+b)
  have exp:=a.limit_bounded hb B G fit A seen
  have bound:a.outputWidth≤w:=by dsimp [outputWidth,w];rw [power_width,power_width];gcongr
  change _≤(v+v)+(w+w)+_+_+8 ∧ _≤(v+v)+(w+w)+_+_+8
  simp only [slotBits];omega

theorem table_bit_work (hb:1<b) (hn:0<n) (B:ℕ) (G:GraphInput n) (A:Labeled n) (matching:AlwaysMatching A)
    (seen:u∈(packets G b A).support) (ids:n≤2^v) :
    a.trafficRows ids*transferWidth b B n v≤trafficBound b n*transferWidth b B n v :=
  Nat.mul_le_mul_right _ (a.assembly_traffic hb hn G A matching seen ids)

end MatchingPTAS.WeightBlocks.ReportArrays
