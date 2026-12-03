import MatchingPTAS.WeightRouterEOFResources
import MatchingPTAS.WeightRouterEOFLimits

/-! Bit encodings for the actual buffers needed after the children return.
The lower-label cache is indexed by occurrence and is never deduplicated.
Sorted blocks can be consumed a single offset at a time. -/
namespace MatchingPTAS.WeightBlocks
open Finset Resources Resources.Serial WeightSparseBank
variable {b n v : ℕ}

def storedEdge (ids:n≤2^v) : Codec (Edge n) (v+v):=⟨edgeCode ids,edgeCode_inj ids⟩
abbrev CacheRow (n w:ℕ) := Edge n × Fin (2^w) × Fin (2^w)

def cacheCodec (ids:n≤2^v) (w M:ℕ) : Codec {ls:List (CacheRow n w) // ls.length≤M} ((v+v+(w+w)+1)*M):=
  listRegisters ((storedEdge ids).pair ((wordCodec w).pair (wordCodec w))) M

def edgeRowsCodec (ids:n≤2^v) (M:ℕ) : Codec {ls:List (Edge n) // ls.length≤M} ((v+v+1)*M):=listRegisters (storedEdge ids) M
def matchedRows (n b:ℕ) := {ls:List {rs:List (Edge n) // rs.length≤n} // ls.length≤b+1}
def matchedCodec (ids:n≤2^v) (b:ℕ) : Codec (matchedRows n b) (((v+v+1)*n+1)*(b+1)) :=
  listRegisters (edgeRowsCodec ids n) (b+1)

namespace ReportArrays
variable {u:Packet b n} (a:ReportArrays u)

def cache := a.reports.map (fun p=>
  let w:=(a.wordOffer p).result
  (p.2.edge,(⟨val w.1,val_lt _⟩ : Fin (2^a.outputWidth)),(⟨val w.2,val_lt _⟩ : Fin (2^a.outputWidth))))

theorem allocated_buffers (hb:1<b) (hn:0<n) (B:ℕ) (G:GraphInput n) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (matching:AlwaysMatching A) (seen:u∈(packets G b A).support) (ids:n≤2^v) :
    let T:=b*(b+Nat.log b n+1)
    let M:=T*n
    (∃ r:{ls:List (CacheRow n a.outputWidth) // ls.length≤M},r.val=a.cache) ∧
    (∃ c:matchedRows n b,c.val.map Subtype.val=a.candidateRows ids) ∧
    ∀i:Fin b,(∃r:{ls:List (Edge n) // ls.length≤M},r.val=(a.tags i).map Prod.fst) ∧
      ∃k:keyRows b B T,k.val.map Subtype.val=sortKeys a.keys i := by
  intro T M
  have count:a.reports.length≤M:=a.reports_length ▸ all_return_sizes A matching G u seen hn hb
  have info:=a.candidate_rows G A matching seen ids
  have each (r) (h:r∈a.candidateRows ids):r.length≤n:=by
    rw [←List.toFinset_card_of_nodup (info.2 r h)]
    exact candidate_card u _ (info.1 ▸ List.mem_map.mpr ⟨r,h,rfl⟩)
  let cs:=(a.candidateRows ids).attach.map (fun r=>(⟨r.val,each r.val r.property⟩ : {rs:List (Edge n) // rs.length≤n}))
  have cl:cs.length≤b+1:=by simp [cs,candidateRows]
  have ce:cs.map Subtype.val=a.candidateRows ids:=by
    simpa only [cs,List.map_map,Function.comp_def] using List.attach_map_subtype_val (a.candidateRows ids)
  refine ⟨⟨⟨a.cache,by simpa [cache] using count⟩,rfl⟩,⟨⟨cs,cl⟩,ce⟩,?_⟩
  intro i
  have cap:u.keys.card≤T:=packet_keys G A u seen ▸ live_count G hn hb
  have eq:=a.sort_key_perm i
  have qs:(sortKeys a.keys i).length≤T:=by rw [eq.length_eq,length_toList];exact (card_le_card (filter_subset _ _)).trans cap
  refine ⟨⟨⟨_,by simpa using (a.tag_length i).trans count⟩,rfl⟩,narrow_key_list B T _ qs ?_⟩
  intro k hk
  let q:=G.records.toList
  have ord:q∈G.orders:=(G.mem_orders _).mpr (.refl _)
  exact live_exponent_precision B hb q (fun x hx=>fit x (mem_toList.mp hx)) k
    (keys_eq G q ord ▸ packet_keys G A u seen ▸ (mem_filter.mp (mem_toList.mp (eq.mem_iff.mp hk))).1)

def assemblyBits (b B n v w:ℕ) :=
  let T:=b*(b+Nat.log b n+1)
  let M:=T*n
  ((v+v+(w+w)+1)*M)+(((v+v+1)*n+1)*(b+1))+((v+v+1)*M)+
    2*((slotBits B b+1)*T)+(v+v+1)*n

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem buffer_space (hb:1<b) (B:ℕ) (G:GraphInput n) (fit:∀x∈G.records,recordBound B x)
    (A:Labeled n) (seen:u∈(packets G b A).support) (v:ℕ) :
    assemblyBits b B n v a.outputWidth≤
      (100*(b+indexBits (b^b)+2)^4)*(n+1)*(B+v+1)*(Nat.log b n+v+1) := by
  let w:=b+indexBits (b^b)+1+powerWidth b (B+b)
  have meters:=a.limit_bounded hb B G fit A seen
  have wfit:a.outputWidth≤w:=by dsimp [w,outputWidth];rw [power_width,power_width];gcongr
  have expand:assemblyBits b B n v a.outputWidth≤assemblyBits b B n v w:=by dsimp [assemblyBits];gcongr
  apply expand.trans
  dsimp only [assemblyBits,w]
  simp only [power_width,slotBits]
  generalize indexBits (b^b)=c
  generalize Nat.log b n=d
  ring_nf
  omega

end ReportArrays
end MatchingPTAS.WeightBlocks
