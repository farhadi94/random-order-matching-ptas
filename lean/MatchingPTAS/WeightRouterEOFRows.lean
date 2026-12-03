import MatchingPTAS.WeightRouterTerminal
import MatchingPTAS.WeightRouterTables
import MatchingPTAS.WeightSerialGreedy

/-! A packet is presented by its held-key array and the actual output
array of each bounded copy. Its rows may have arbitrary order. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Finset Resources Resources.Serial UnknownLength
variable {b n : ℕ}

structure ReportArrays (u : Packet b n) where
  table : List (Key b × List (Record n))
  unique : (table.map Prod.fst).Nodup
  keyset : (table.map Prod.fst).toFinset=u.keys
  source : ∀p∈table,p.2.Perm (lookup u p.1).toList

namespace ReportArrays
variable {u:Packet b n} (a:ReportArrays u)

def keys := a.table.map Prod.fst
def children (k : Key b) := ((lookupKey k a.table).result).getD []

theorem key_mem (k : Key b) : k∈a.keys ↔ k∈u.keys:=by rw [←a.keyset];exact List.mem_toFinset.symm

theorem child_perm (k : Key b) : (a.children k).Perm (lookup u k).toList := by
  unfold children;rw [lookupKey_eq]
  cases eq:a.table.lookup k with
  | none=>
    have absent:k∉u.keys:=by
      intro hk
      obtain ⟨p,hp,eg⟩:=List.mem_map.mp ((a.key_mem _).mpr hk)
      have unequal:=(List.lookup_eq_none_iff.mp eq) p hp
      simp [eg] at unequal
    simp [lookup,absent]
  | some rows=>
    obtain ⟨pre,post,split,_⟩:=List.lookup_eq_some_iff.mp eq
    exact a.source (k,rows) (split ▸ List.mem_append_right _ List.mem_cons_self)

def reports := a.keys.flatMap (fun k=>(a.children k).map (fun x=>(k,x)))

theorem reports_mem (k:Key b) (x:Record n) : (k,x)∈a.reports ↔ k∈u.keys ∧ x∈lookup u k := by
  simp only [reports,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨l,hl,z,hz,rfl,rfl⟩
    exact ⟨(a.key_mem _).mp hl,mem_toList.mp ((a.child_perm _).mem_iff.mp hz)⟩
  · rintro ⟨h,y⟩
    exact ⟨k,(a.key_mem _).mpr h,x,(a.child_perm _).mem_iff.mpr (mem_toList.mpr y),rfl,rfl⟩

theorem reports_length : a.reports.length=∑k∈u.keys,(lookup u k).card:=by
  have eq : a.keys.Perm u.keys.toList:=(List.perm_ext_iff_of_nodup a.unique (nodup_toList _)).mpr (fun k=>(a.key_mem k).trans mem_toList.symm)
  calc
    a.reports.length = (a.keys.map (fun k=>(lookup u k).card)).sum:=by
      simp only [reports,List.length_flatMap,List.length_map]
      congr 1
      apply List.map_congr_left
      intro k _
      simpa using (a.child_perm k).length_eq
    _ = _:=((eq.map _).sum_eq).trans (Finset.sum_map_toList ..)

def offers (hb:1<b) := a.reports.map (fun p=>rescale b hb p.1 p.2)

theorem offers_correct (hb:1<b) : (a.offers hb).toFinset=offered hb u.keys (lookup u) := by
  ext x
  simp only [offers,List.mem_toFinset,List.mem_map,offered,mem_biUnion,mem_image]
  constructor
  · rintro ⟨⟨k,r⟩,m,rfl⟩
    obtain ⟨h,h'⟩:=(a.reports_mem _ _).mp m
    exact ⟨k,h,r,h',rfl⟩
  · rintro ⟨k,h,r,hr,rfl⟩
    exact ⟨(k,r),(a.reports_mem _ _).mpr ⟨h,hr⟩,rfl⟩

theorem child_facts (G : GraphInput n) (A:Labeled n) (matching:AlwaysMatching A) (seen:u∈(packets G b A).support)
    (k:Key b) :
    let edges:=(a.children k).map Record.edge
    edges.Nodup ∧ WeightMerge.IsMatching WeightModel.ends edges.toFinset := by
  intro edges
  by_cases member:k∈u.keys
  · let F:=input G b k.1 k.2
    have law : lookup u k∈(labeledOutput A F).support:=by
      rw [←packet_marginal G A k (packet_keys G A u seen ▸ member)]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨u,seen,rfl⟩
    have sub:=output_retained A F _ law
    have inj:=record_injective F
    have has (x)(mem:x∈a.children k):x∈lookup u k:=mem_toList.mp ((a.child_perm _).mem_iff.mp mem)
    have one:=List.Nodup.map_on (f:=Record.edge) (fun x hx y hy=>inj (sub (has x hx)) (sub (has y hy))) ((a.child_perm _).nodup_iff.mpr (nodup_toList _))
    have setEq : edges.toFinset=edgeSet (lookup u k):=by
      ext edge
      simp only [edges,List.mem_toFinset,List.mem_map,edgeSet,mem_image]
      exact exists_congr (fun r=>and_congr_left (fun _=>(a.child_perm _).mem_iff.trans mem_toList))
    obtain ⟨q,_,hs⟩:=(PMF.mem_support_bind_iff _ _ _).mp law
    obtain ⟨s,_,hQ⟩:=(PMF.mem_support_bind_iff _ _ _).mp hs
    exact ⟨one,setEq ▸ (WeightModel.matching_iff _).mpr (matching s _ hQ)⟩
  · have empty:=a.child_perm k
    simp [lookup,member] at empty
    simp [edges,empty,WeightMerge.IsMatching]

end ReportArrays
end MatchingPTAS.WeightBlocks
