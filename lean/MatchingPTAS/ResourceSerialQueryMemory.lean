import MatchingPTAS.ResourceSerialRootMasks
import MatchingPTAS.ResourceSerialCacheVisits
import MatchingPTAS.ResourceScratchEnvelope

namespace MatchingPTAS.Resources.Serial
open LocalPatterns

/-- All keys of the prepared truth table and all of its nested lookups
are subsets of the same physical reference buffer, even if it includes
repeated labels. The six callback intermediates have the same provenance. -/
theorem actual_query_memory {n k cap b v} (ids:n≤2^v) (r : TestRecipe k b)
    (B u z D W radius j K : ℕ) (s : Frame n k cap b) (slot : Fin k) (unit : Record n→ℕ)
    (x : Fin n) (deg:j≤D) (df:D<2^z) (nv:n<2^z) (nf:r.newCutoff+1<2^z) (ofit:r.oldCutoff+1<2^z)
    (sf:r.seedLimit+1<2^z) (rows:∀e∈workRows s.scratch[slot.val],recordBound B e)
    (bank:∀i : Fin k,∀e∈s.boxes[i.val].rows,recordBound B e)
    (wt:∀e,retainedWeight (fun i : Fin k=>s.boxes[i.val]) unit e≤W) (fw:D*W<2^u) :
    let es:=readView ((workRows s.scratch[slot.val]).map Record.edge).dedup x radius
    ∀f : Fin j→Fin es.length,
    let key:=(tupleSet f).image es.get
    key.card≤D ∧ key⊆(pool s).toFinset ∧
      (supports key).length≤2^D ∧
      (∀A∈coefficientVisits K key,A⊆(pool s).toFinset) ∧
      (∀T∈supports key,∀G∈callbackRows ids r B u z s slot unit T,G⊆(pool s).toFinset) := by
  intro es f key
  have size : key.card≤D:=by
    have t : (tupleSet f).card≤j:=Finset.card_image_le.trans_eq (by simp)
    exact (Finset.card_image_le.trans t).trans deg
  have held:key⊆(pool s).toFinset:=by
    intro y member
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp member
    exact marker_pool s slot x radius (List.mem_toFinset.mpr (List.get_mem ..))
  refine ⟨size,held,(support_length key).le.trans (Nat.pow_le_pow_right (by decide) size),?_,?_⟩
  · intro A mem;exact ((visits_size K D key size).2 A mem).trans held
  · intro T h G g
    have sub:=((support_member key T).mp h)
    exact (callback_mask_sources ids r B u z D W s slot unit T (sub.trans held)
      ((Finset.card_le_card sub).trans size) df nv nf ofit sf rows bank wt fw G g).2

/-- The truth-table keys and Boolean answers may be materialized together.
A physical mask per row is sufficient, even when the same edge occurred in
several slots. The proof is independent of Boolean labels. -/
def tableCodec {n k cap b} (s : Frame n k cap b) (m : ℕ) :
    Codec (Vector (PoolSet (pool s)×Bool) m) (((pool s).length+1)*m) :=
  (((poolCodec (pool s)).pair boolCodec).vec m)

theorem held_tables {n k cap b} (s : Frame n k cap b) (D : ℕ) (S : Finset (Edge n))
    (h:S⊆(pool s).toFinset) (sz:S.card≤D) (test:Finset (Edge n)→WithGates Bool) :
    let t:=queryTable test (supports S)
    (∀a∈t,a.1⊆(pool s).toFinset) ∧ ((pool s).length+1)*t.length≤(2*k*cap+1)*2^D := by
  intro t;constructor
  · intro a ha;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ha;exact ((support_member ..).mp hq).trans h
  · change _*(queryTable test (supports S)).length≤_
    rw [queryTable,List.length_map,support_length]
    exact Nat.mul_le_mul (Nat.add_le_add_right (pool_length s) _) (Nat.pow_le_pow_right (by decide) sz)

end MatchingPTAS.Resources.Serial
