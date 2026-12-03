import MatchingPTAS.SamplingStagePartition
import MatchingPTAS.CausalArchiveCapacity

/-! At any instant a slot accounts for the records it already holds
and the unread records on which its current policy votes. A reference
is their union over the earlier slots. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength
open scoped Classical
variable {n k cap b : ℕ}

def slotRecords (B : Vector (Box (Record n) cap) k) (v : Record n→Vector Bool k)
    (U : Finset (Record n)) (j : Fin k) := B[j.val].rows.toFinset∪U.filter (fun x=>(v x)[j.val])

theorem tagged_as_slots (B : Vector (Box (Record n) cap) k) (v : Record n→Vector Bool k)
    (U : Finset (Record n)) (d : ℕ) :
    tagged B v d U=(univ.filter (fun j : Fin k=>j.val<d)).biUnion (slotRecords B v U) := by
  ext x;simp only [tagged,maskRows,slotRecords,mem_union,mem_filter,mem_biUnion,mem_univ,true_and,List.mem_toFinset,List.mem_filter,before_iff,knownTags,Vector.getElem_ofFn,decide_eq_true_eq]
  constructor
  · rintro (⟨_,j,jd,held⟩|⟨inU,j,jd,voted⟩)
    · exact ⟨j,jd,Or.inl held⟩
    · exact ⟨j,jd,Or.inr ⟨inU,voted⟩⟩
  · rintro ⟨j,jd,past|future⟩
    · exact Or.inl ⟨(sourceRows_iff B x).mpr ⟨j,past⟩,j,jd,past⟩
    · exact Or.inr ⟨future.1,j,jd,future.2⟩

theorem sparse_before (B : Vector (Box (Record n) cap) k) (v : Record n→Vector Bool k)
    (U : Finset (Record n)) (d : ℕ) (budget : Fin k→ℕ)
    (safe : ∀j : Fin k,j.val<d→(slotRecords B v U j).card≤budget j) :
    (tagged B v d U).card≤∑j∈univ.filter (fun j : Fin k=>j.val<d),budget j := by
  rw [tagged_as_slots]
  exact card_biUnion_le.trans (sum_le_sum (fun j h=>safe j (mem_filter.mp h).2))

theorem stored_room (B : Vector (Box (Record n) cap) k) (v : Record n→Vector Bool k)
    (U : Finset (Record n)) (j : Fin k) (x : Record n) (unread : x∈U) (yes : (v x)[j.val]=true)
    (fresh : x∉B[j.val].rows) (distinct : B[j.val].rows.Nodup)
    (budget : (slotRecords B v U j).card≤cap) : B[j.val].rows.length<cap := by
  have sub : insert x B[j.val].rows.toFinset⊆slotRecords B v U j := by
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · exact mem_union_right _ (mem_filter.mpr ⟨unread,yes⟩)
    · exact mem_union_left _ h
  have h:= (card_le_card sub).trans budget
  simp only [card_insert_of_notMem (fun h=>fresh (List.mem_toFinset.mp h)),List.toFinset_card_of_nodup distinct] at h;omega

theorem buffer_room (B : Vector (Box (Record n) cap) k) (v : Record n→Vector Bool k)
    (U : Finset (Record n)) (d : ℕ) (x : Record n) (buf : List (Record n))
    (unread : x∈U) (fresh : x∉buf) (accepted : beforeHit d (v x)=true)
    (distinct : buf.Nodup) (held : buf.toFinset⊆tagged B v d U) (space : (tagged B v d U).card≤cap) :
    buf.length<cap := by
  have sub : insert x buf.toFinset⊆tagged B v d U:=by
    intro y hy;rcases mem_insert.mp hy with rfl|hy
    · exact mem_union_right _ (mem_filter.mpr ⟨unread,accepted⟩)
    · exact held hy
  have h:=(card_le_card sub).trans space
  simp only [card_insert_of_notMem (fun hh=>fresh (List.mem_toFinset.mp hh)),List.toFinset_card_of_nodup distinct] at h;omega

theorem saved_rows_eq (B : Vector (Box (Record n) cap) k) (v : Record n→Vector Bool k)
    (j : Fin k) (x : Record n) (live : isStopped B[j.val]=false)
    (room : (v x)[j.val]=true→B[j.val].rows.length<cap) :
    (saveVotes B (v x) x)[j.val].rows=if (v x)[j.val] then x::B[j.val].rows else B[j.val].rows := by
  simp only [saveVotes,Vector.getElem_ofFn]
  split <;> rename_i h
  · cases eq : B[j.val] with
    | stopped=>simp [eq,isStopped] at live
    | live old small=>
      have r : old.length<cap:=by simpa [eq,Box.rows] using room h
      simp [Box.offer,Box.rows,r]
  · rfl

theorem conserve_slot (B : Vector (Box (Record n) cap) k) (v : Record n→Vector Bool k)
    (j : Fin k) (x : Record n) (U : Finset (Record n)) (unread : x∈U) (live : isStopped B[j.val]=false)
    (room : (v x)[j.val]=true→B[j.val].rows.length<cap) :
    slotRecords (saveVotes B (v x) x) v (U.erase x) j=slotRecords B v U j := by
  unfold slotRecords
  rw [saved_rows_eq B v j x live room]
  ext y
  by_cases hit : (v x)[j.val]=true <;> by_cases eq : y=x <;> simp_all [mem_union,mem_filter]

end MatchingPTAS.CausalCall
