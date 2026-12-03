import MatchingPTAS.WeightRouterEOFSelection
import MatchingPTAS.WeightRouterEOFBuffers
/-! Raw, ordered integer records can remain resident while the rescaled
offer cache and matching arrays are built. Their blocks align with the
independently stored key directory. -/
namespace MatchingPTAS.WeightBlocks.ReportArrays
open Finset Resources Resources.Serial
variable {n b v:ℕ} {u:Packet b n} (a:ReportArrays u)

def rawLists (n B T:ℕ) := {ls:List {ys:List (SmallRecord n B) // ys.length≤n} // ls.length≤T}
def rawBits (n b v:ℕ) := ((v+v+(indexBits (b^b)+indexBits (b^b))+1)*n+1)*(b*(b+Nat.log b n+1))

def rawCodec (ids:n≤2^v) (b:ℕ) : Codec (rawLists n (indexBits (b^b)) (b*(b+Nat.log b n+1))) (rawBits n b v) :=
  listRegisters (listRegisters ⟨packRecord ids,packRecord_injective ids⟩ n) _

theorem raw_buffers (hb:1<b) (hn:0<n) (G:GraphInput n) (A:Labeled n) (matching:AlwaysMatching A)
    (live:u∈(packets G b A).support) :
    ∃ls:rawLists n (indexBits (b^b)) (b*(b+Nat.log b n+1)),ls.val.map (fun q=>q.val.map Subtype.val)=a.table.map Prod.snd := by
  let T:=b*(b+Nat.log b n+1)
  let c:=indexBits (b^b)
  have count:a.table.length≤T:=by
    have eq : (a.table.map Prod.fst).toFinset=u.keys:=a.keyset
    have limit:u.keys.card≤T:=packet_keys G A u live ▸ live_count G hn hb
    rw [←eq,List.toFinset_card_of_nodup a.unique,List.length_map] at limit
    exact limit
  have each (p)(hp:p∈a.table) : ∃ys:{zs:List (SmallRecord n c)//zs.length≤n},ys.val.map Subtype.val=p.2 := by
    let k:=p.1
    have hk:k∈u.keys:=a.keyset ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
    let H:=input G b k.1 k.2
    have obs:lookup u k∈(labeledOutput A H).support:=by
      rw [←packet_marginal G A k (packet_keys G A u live ▸ hk)]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨u,live,rfl⟩
    have source:=output_retained A H _ obs
    obtain ⟨_,_,visit⟩:=(PMF.mem_support_bind_iff _ _ _).mp obs
    obtain ⟨s,_,last⟩:=(PMF.mem_support_bind_iff _ _ _).mp visit
    have num: (lookup u k).card≤n:=matching_record_count H _ source (matching s _ last)
    have ordered:=a.source p hp
    have size:p.2.length≤n:=ordered.length_eq.trans_le ((Finset.length_toList _).le.trans num)
    let elt (x:{z // z∈p.2}) : SmallRecord n c:=⟨x.val,child_input_precision hb G k x.val (source (mem_toList.mp (ordered.mem_iff.mp x.property)))⟩
    let ys:=p.2.attach.map elt
    refine ⟨⟨ys,?_⟩,?_⟩
    · exact (List.length_map (as:=p.2.attach) elt).le.trans (by simpa using size)
    · change (p.2.attach.map elt).map Subtype.val=p.2
      exact (List.map_map (g:=Subtype.val) (l:=p.2.attach) (f:=elt)).trans (List.attach_map_subtype_val p.2)
  let rows:=a.table.attach.map (fun i=>Classical.choose (each i.val i.property))
  refine ⟨⟨rows,by simpa [rows] using count⟩,?_⟩
  change (a.table.attach.map _).map _=_
  rw [List.map_map]
  calc
    _=a.table.attach.map (fun i=>i.val.2):=by
      apply List.map_congr_left
      intro i _
      exact Classical.choose_spec (each i.val i.property)
    _=a.table.map Prod.snd:=by simpa only [List.map_map,Function.comp_def] using congrArg (List.map Prod.snd) (List.attach_map_subtype_val a.table)

end MatchingPTAS.WeightBlocks.ReportArrays
