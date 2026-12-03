import MatchingPTAS.ResourceFrameLayout
import MatchingPTAS.ResourcePriceWork
import MatchingPTAS.ResourceDecoderCost
import MatchingPTAS.ResourceKnownController

/-! # Space of real intermediate sparse graphs and endpoint masks
Every acquisition subgraph is a subset of a capped physical reference array. Each EOF decoder subgraph is a subset of retained original records. A packed
membership mask uses one bit per *physical row*, including duplicates. -/
namespace MatchingPTAS.Resources
open Improvement

def workRows {n cap} : WorkSlot n cap→List (Record n)
  | .reference _ rows=>rows.rows
  | _=>[]

def pool {n k cap b} (s : Frame n k cap b) :=
  ((retained (fun j : Fin k=>s.boxes[j.val]) ++
   (List.finRange k).flatMap (fun j=>workRows s.scratch[j.val])).map Record.edge)

theorem pool_length {n k cap b} (s : Frame n k cap b) : (pool s).length≤2*k*cap := by
  have listCap (f : Fin k→List (Record n)) (fit : ∀j,(f j).length≤cap) (js : List (Fin k)) :
      (js.flatMap f).length≤js.length*cap := by
    induction js with
    | nil=>simp
    | cons j js ih=>have h:=fit j;simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul];omega
  have wfit (j : Fin k) : (workRows s.scratch[j.val]).length≤cap:=by
    cases s.scratch[j.val] with
    | reference _ r=>exact r.rows_le
    | _=>simp [workRows]
  have h1:=listCap _ (fun j=>s.boxes[j.val].rows_le) (List.finRange k)
  have h2:=listCap _ wfit (List.finRange k)
  simp only [List.length_finRange] at h1 h2
  simp only [pool,List.length_map,List.length_append,retained]
  nlinarith only [h1,h2]

theorem permanent_pool {n k cap b} (s : Frame n k cap b) :
    retainedGraph (fun j : Fin k=>s.boxes[j.val])⊆(pool s).toFinset := by
  intro e he
  rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨r,hr,rfl⟩
  apply List.mem_toFinset.mpr;apply List.mem_map.mpr
  exact ⟨r,List.mem_append_left _ hr,rfl⟩

theorem marker_pool {n k cap b} (s : Frame n k cap b) (j : Fin k) (v : Fin n) (radius : ℕ) :
    (readView ((workRows s.scratch[j.val]).map Record.edge).dedup v radius).toFinset⊆(pool s).toFinset := by
  intro e he
  have hm:=List.mem_filter.mp (List.mem_toFinset.mp he)
  rcases List.mem_map.mp (List.mem_dedup.mp hm.1) with ⟨r,hr,rfl⟩
  apply List.mem_toFinset.mpr;apply List.mem_map.mpr
  exact ⟨r,List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,by simp,hr⟩),rfl⟩

abbrev PoolSet {α : Type*} [DecidableEq α] (rows : List α) := {s : Finset α // s ⊆ rows.toFinset}

def poolSlots {α : Type*} [DecidableEq α] (rows : List α) (s : PoolSet rows) :=
  (Finset.univ : Finset (Fin rows.length)).filter (fun i=>rows.get i∈s.val)

def poolCodec {α : Type*} [DecidableEq α] (rows : List α) : Codec (PoolSet rows) rows.length where
  put:=fun s=>(maskCodec rows.length).put (poolSlots rows s)
  inj:=by
    intro s t h
    have bits:=(maskCodec rows.length).inj h
    apply Subtype.ext;ext e
    by_cases inside:e∈rows
    · obtain ⟨i,eq⟩:=List.mem_iff_get.mp inside
      have both:=Finset.ext_iff.mp bits i
      subst e;simpa [poolSlots] using both
    · have ns : e∉s.val:=fun h=>inside (List.mem_toFinset.mp (s.property h))
      have nt : e∉t.val:=fun h=>inside (List.mem_toFinset.mp (t.property h))
      simp [ns,nt]

theorem subset_masks {n k cap b} (s : Frame n k cap b) {E : Finset (Edge n)} (covered : E⊆(pool s).toFinset)
    (w : Edge n→ℕ) (u : Finset (Fin n)) :
    fastOpt (inducedEdges E u) w ⊆ (pool s).toFinset := by
  rw [fastOpt_eq]
  exact ((localOpt_spec (inducedEdges E u) w).1.1.trans (Finset.filter_subset ..)).trans covered

/-- A simultaneous bank of e sparse graph masks, h endpoint masks, and V
ordinary w-bit scalar registers. This applies to arbitrarily chosen
intermediate masks as soon as they have the physical-row provenance above. -/
def sparseScratchCodec {n k cap b} (s : Frame n k cap b) (e h V w : ℕ) :
    Codec (Vector (PoolSet (pool s)) e × Vector (Finset (Fin n)) h × Vector (Fin (2^w)) V)
      ((pool s).length*e+(n*h+w*V)) :=
  ((poolCodec (pool s)).vec e).pair (((maskCodec n).vec h).pair ((wordCodec w).vec V))

theorem sparse_scratch_bits {n k cap b} (s : Frame n k cap b) (e h V w : ℕ) :
    (pool s).length*e+(n*h+w*V)≤2*k*cap*e+n*h+w*V := by
  have p:=Nat.mul_le_mul_right e (pool_length s);omega

end MatchingPTAS.Resources
