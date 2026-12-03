import MatchingPTAS.WeightRouterEOFCanonical
import MatchingPTAS.ResourceSerialRegions

/-! Decode the actual binary subset cursor into an ordered local edge list.
Only the induced array and one binary address are needed, including ties. -/
namespace MatchingPTAS.Resources.Serial
open Finset Improvement WeightBlocks
variable {n:ℕ}

def addressMask (edges:List (Edge n)) (z:Fin (2^edges.length)) :=
  let m:=edges.length
  let w:=m+2
  let ds:=radix (fromNat w 2) m (fromNat w z.val)
  let selected:=fun i=>equal (ds.result i) (fromNat w 1)
  let rows:=((List.finRange m).filter (fun i=>(selected i).result)).map edges.get
  (⟨rows,ds.gates+∑i,(selected i).gates⟩:WithGates (List (Edge n)))

theorem address_mask (S:Finset (Edge n)) (z:Fin (2^(edgeArray S).length)) :
    let es:=edgeArray S
    let m:=es.length
    let w:=m+2
    let c:=addressMask es z
    c.result=edgeArray (maskSet es.get z) ∧
    c.gates=m*(w*(6*(w+1)))+m*(3*w) := by
  intro es m w c
  have base:2<2^w:=by
    have h:2≤w:=by dsimp [w];omega
    exact (by decide:2<2^2).trans_le (Nat.pow_le_pow_right (by decide) h)
  have ix:z.val<2^w:=z.isLt.trans_le (Nat.pow_le_pow_right (by decide) (show m≤m+2 by omega))
  have ds:=tuple_wires (by decide:0<2) base z ix
  let bits:=radix (fromNat w 2) m (fromNat w z.val)
  let test:=fun i:Fin m=>equal (bits.result i) (fromNat w 1)
  have valid (i:Fin m):(test i).result=true ↔ (finFunctionFinEquiv.symm z i : Fin 2)=1:=by
    rw [(equal_spec ..).1,fromNat_val _ _ (by omega : 1<2^w),show val (bits.result i)=_ from ds.1 i]
    exact ⟨fun q=>Fin.ext q,fun q=>congrArg Fin.val q⟩
  let rows:=((List.finRange m).filter (fun i=>(test i).result)).map es.get
  have cover:rows.toFinset=maskSet es.get z:=by
    ext e
    simp only [rows,List.mem_toFinset,List.mem_map,List.mem_filter,List.mem_finRange,true_and,valid,maskSet,Finset.mem_image,Finset.mem_filter,Finset.mem_univ]
  have all:(List.finRange m).map es.get=es:=by simp [m]
  have sub:rows.Sublist es:=all ▸ (List.filter_sublist (l:=List.finRange m)).map es.get
  have nd:rows.Nodup:=sub.nodup (Finset.sort_nodup S byEndpoint)
  have pw:rows.Pairwise byEndpoint:=(Finset.pairwise_sort S byEndpoint).sublist sub
  constructor
  · change rows=(maskSet es.get z).sort byEndpoint
    rw [←cover];exact ((List.toFinset_sort byEndpoint nd).mpr pw).symm
  · have gate (i:Fin m):(test i).gates=3*w:=(equal_spec ..).2
    change bits.gates+(∑i,(test i).gates)=_
    rw [show bits.gates=_ from ds.2]
    simp only [gate,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    rfl

end MatchingPTAS.Resources.Serial
