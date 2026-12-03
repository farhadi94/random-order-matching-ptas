import MatchingPTAS.WeightRouterEOFRender

namespace MatchingPTAS.WeightBlocks
open Finset Resources Resources.Serial
variable {b n v : ℕ}

def greedyPush (ids:n≤2^v) (s:WithGates (List (Edge n))) (e:Edge n) :=
  let free:=checkAll (apart ids e) s.result 0
  (⟨if free.result then e::s.result else s.result,s.gates+free.gates⟩ : WithGates (List (Edge n)))

def greedyLoop (ids:n≤2^v) (xs:List (Edge n)) := xs.foldl (greedyPush ids) ⟨[],0⟩

theorem greedy_loop_eq (ids:n≤2^v) (xs:List (Edge n)) : greedyLoop ids xs.reverse=greedyScan ids xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [greedyLoop,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change greedyPush ids (greedyLoop ids xs.reverse) x=_
    rw [ih]
    rfl

theorem greedy_register_edges (ids:n≤2^v) (processed:List (Edge n)) : (greedyLoop ids processed).result.length≤n := by
  have eq:greedyLoop ids processed=greedyScan ids processed.reverse:=by simpa using greedy_loop_eq ids processed.reverse
  rw [eq,←List.toFinset_card_of_nodup (greedy_distinct ids processed.reverse),(greedy_scan ids processed.reverse).1]
  exact matching_card_vertices ((WeightModel.matching_iff _).mp (WeightMerge.greedy_matching _ _))

namespace ReportArrays
variable {u:Packet b n} (a:ReportArrays u)

theorem tag_length (i:Fin b) : (a.tags i).length≤a.reports.length := by
  let gs:=fun k:Key b=>(a.children k).length
  have proper:=a.sort_key_perm i
  have amt:(a.tags i).length=∑k∈u.keys.filter (fun k=>k.1=i),(lookup u k).card:=by
    have each (ks:List (Key b)) :
        (ks.flatMap (fun k=>keyTags k (a.children k))).length=(ks.map (fun k=>(lookup u k).card)).sum:=by
      induction ks with
      | nil=>rfl
      | cons k more ih=>
        simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,ih]
        simp [keyTags,(a.child_perm k).length_eq]
    exact (each _).trans (((proper.map _).sum_eq).trans (Finset.sum_map_toList ..))
  rw [amt,a.reports_length]
  exact Finset.sum_le_sum_of_subset (filter_subset _ _)

noncomputable def preparationCost (ids:n≤2^v) :=
  (a.keys.map (fun k=>(lookupKey k a.table).gates)).sum +
  ((univ : Finset (Fin b)).toList.map (fun i=>
    (keyOrder a.keys i).gates+
    (((sortKeys a.keys i).map (fun k=>(lookupKey k a.table).gates)).sum+
    (greedyScan ids ((a.tags i).map Prod.fst)).gates))).sum

theorem preparation (hn:0<n) (hb:1<b) (G:GraphInput n) (A:Labeled n) (matching:AlwaysMatching A)
    (seen:u∈(packets G b A).support) (ids:n≤2^v) (h:ℕ) (bound:∀k∈a.keys,keyWidth k≤h) :
    let T:=b*(b+Nat.log b n+1)
    let M:=T*n
    let scan:=T^2*(3*b+3*h+5)
    let sort:=T*(3*b)+T^2*(12*h+13)
    a.preparationCost ids≤scan+b*(sort+(scan+M^2*(12*v+4))) := by
  intro T M scan sort
  have sk:a.keys.length≤T:=by
    change (a.table.map Prod.fst).length≤T
    rw [←List.toFinset_card_of_nodup a.unique,a.keyset,packet_keys G A u seen]
    exact live_count G hn hb
  have labels:a.reports.length≤M:=a.reports_length ▸ all_return_sizes A matching G u seen hn hb
  have search (ks:List (Key b)) (tiny:ks.length≤T) (subset:∀k∈ks,k∈a.keys) :
      (ks.map (fun k=>(lookupKey k a.table).gates)).sum≤scan:=by
    have per (k) (present:k∈ks) : (lookupKey k a.table).gates≤T*(3*b+3*h+5):=by
      have size:a.table.length≤T:=by simpa [keys] using sk
      exact (lookup_key k a.table h (bound _ (subset _ present)) (fun p hp=>bound _ (List.mem_map.mpr ⟨p,hp,rfl⟩))).2.trans (Nat.mul_le_mul_right _ size)
    have total:=List.sum_le_card_nsmul (ks.map (fun k=>(lookupKey k a.table).gates)) (T*(3*b+3*h+5)) (by
      intro z m;obtain ⟨k,hk,rfl⟩:=List.mem_map.mp m;exact per _ hk)
    rw [List.length_map,nsmul_eq_mul,Nat.cast_id] at total
    apply total.trans
    calc
      _≤T*(T*(3*b+3*h+5)):=Nat.mul_le_mul_right _ tiny
      _=scan:=by dsimp [scan];ring
  have directory:=search a.keys sk (fun _ h=>h)
  let cost:=fun i:Fin b=>(keyOrder a.keys i).gates+(((sortKeys a.keys i).map (fun k=>(lookupKey k a.table).gates)).sum+(greedyScan ids ((a.tags i).map Prod.fst)).gates)
  have each (i : Fin b) : cost i ≤sort+(scan+M^2*(12*v+4)):=by
    have sortCost: (keyOrder a.keys i).gates≤sort:=(key_order _ i h bound).2.2.trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ sk) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sk 2)))
    have keyset:=a.sort_key_perm i
    have keycount:(sortKeys a.keys i).length≤T:=by
      rw [keyset.length_eq,length_toList]
      apply (card_le_card (filter_subset _ _)).trans
      rwa [←a.keyset,List.toFinset_card_of_nodup a.unique]
    have seekers:=search _ keycount (fun k hk=>(a.key_mem _).mpr (mem_filter.mp (mem_toList.mp (keyset.mem_iff.mp hk))).1)
    have lg:=List.length_map (as:=a.tags i) Prod.fst
    have merge: (greedyScan ids ((a.tags i).map Prod.fst)).gates≤M^2*(12*v+4) :=
      (greedy_scan ids _).2.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (lg ▸ (a.tag_length i).trans labels) 2))
    exact Nat.add_le_add sortCost (Nat.add_le_add seekers merge)
  have all:=List.sum_le_card_nsmul ((univ : Finset (Fin b)).toList.map cost) (sort+(scan+M^2*(12*v+4))) (by
    intro z hz;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hz;exact each i)
  exact Nat.add_le_add directory (by simpa using all)

theorem peak_edge_rows (G:GraphInput n) (A:Labeled n) (matching:AlwaysMatching A) (seen:u∈(packets G b A).support)
    (ids:n≤2^v) : ((a.candidateRows ids).map List.length).sum≤(b+1)*n := by
  obtain ⟨values,proper⟩:=a.candidate_rows G A matching seen ids
  have each (rs) (hr:rs∈a.candidateRows ids):rs.length≤n:=by
    rw [←List.toFinset_card_of_nodup (proper rs hr)]
    exact candidate_card u _ (values ▸ List.mem_map.mpr ⟨rs,hr,rfl⟩)
  have cap:=List.sum_le_card_nsmul ((a.candidateRows ids).map List.length) n (by
    intro x hx;obtain ⟨rs,hr,rfl⟩:=List.mem_map.mp hx;exact each rs hr)
  simpa [candidateRows] using cap

end ReportArrays
end MatchingPTAS.WeightBlocks
