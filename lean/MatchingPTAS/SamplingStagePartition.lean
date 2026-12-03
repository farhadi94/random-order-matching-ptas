import MatchingPTAS.SamplingDateProjection
import MatchingPTAS.SamplingOriginalChronology

/-! The records offered during a digit stage are exactly those removed
from the unread universe. Both older tagged graphs stay fixed. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources SamplingDriver Finset UnknownLength PrefixOrders PriceRound
open scoped Classical
variable {n k cap b m : ℕ}

theorem partition_dates {A : Type} [DecidableEq A] (ids : A→Fin m) (old : List A) (U : Finset A)
    (p d : Fin m→Option Bool) (a b c : List A) :
    let ds:=stageDates ids old U p d
    a∈orders ds.first → b∈orders ds.second → c∈orders ds.third →
    (a++b++c).toFinset∪ds.rest=U ∧ Disjoint (a++b++c).toFinset ds.rest := by
  intro ds ha hb hc
  simp only [List.toFinset_append,order_set ha,order_set hb,order_set hc]
  constructor
  · ext x
    simp only [ds,stageDates,mem_union,mem_sdiff,mem_filter]
    tauto
  · rw [Finset.disjoint_left];intro x a b
    simp only [ds,stageDates,mem_union,mem_sdiff,mem_filter] at a b
    tauto

theorem marker_representation (c : CopyCode n k cap b) (j : Fin k) (f : Frame n k cap b)
    (vote : Record n→Vector Bool k) (U : Finset (Record n)) (d : ℕ)
    (definition : ∀bits x,c.ref (c.group j) bits x=beforeHit d bits) :
    let old:=(visible c f (c.group j)).filter (surviving f.censors[(c.group j).val])
    edgeSet (old.toFinset ∪ U.filter (fun x=>ReadKind.reference.recognizes c j f vote x))=
      clear f.censors[(c.group j).val] (edgeSet (tagged f.boxes vote d U)) := by
  intro old
  ext e
  simp only [edgeSet,Finset.mem_image,mem_union,tagged,maskRows,List.mem_toFinset,List.mem_filter,
    clear,mem_filter,old,visible,ReadKind.recognizes,Bool.and_eq_true_iff,surviving,decide_eq_true_eq,definition]
  constructor
  · rintro ⟨x,⟨⟨h,hit⟩,lo,hi⟩|⟨h,hit,lo,hi⟩,rfl⟩
    · exact ⟨⟨x,Or.inl ⟨h,hit⟩,rfl⟩,lo,hi⟩
    · exact ⟨⟨x,Or.inr ⟨h,hit⟩,rfl⟩,lo,hi⟩
  · rintro ⟨⟨x,known,rfl⟩,lo,hi⟩
    exact ⟨x,known.elim (fun h=>Or.inl ⟨h,lo,hi⟩) (fun ⟨u,tag⟩=>Or.inr ⟨u,tag,lo,hi⟩),rfl⟩

theorem reference_occurrences (c : CopyCode n k cap b) (j : Fin k) (f : Frame n k cap b)
    (v : Record n→Vector Bool k) (s : StageRecords n) (d : ℕ)
    (ref : ∀bits x,c.ref (c.group j) bits x=beforeHit d bits)
    (old : ∀x∈s.replay,x∈visible c f (c.group j)) :
    (s.observed c j f v).toFinset⊆tagged f.boxes v d s.first.toFinset := by
  intro x hx
  rcases List.mem_append.mp (List.mem_toFinset.mp hx) with fresh|prior
  · obtain ⟨mem,hit⟩:=List.mem_filter.mp (List.mem_reverse.mp fresh)
    have yes:=(Bool.and_eq_true_iff.mp hit).1
    rw [ref] at yes
    exact mem_union_right _ (mem_filter.mpr ⟨List.mem_toFinset.mpr mem,yes⟩)
  · obtain ⟨held,marked⟩:=List.mem_filter.mp (old x prior)
    rw [ref] at marked
    exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨held,marked⟩))

theorem stage_tags (c : CopyCode n k cap b) (j : Fin k) (i : ℕ) (f : Frame n k cap b)
    (v : Record n→Vector Bool k) (s : StageRecords n) (U tail : Finset (Record n)) (d : ℕ)
    (partition : (s.first++s.second++s.third).toFinset∪tail=U)
    (newRows : ∀x∈U,x∉sourceRows f.boxes)
    (endLive : ∀j' : Fin k,isStopped (s.read c j i f v).boxes[j'.val]=false) :
    tagged (s.read c j i f v).boxes v d tail=tagged f.boxes v d U := by
  let xs:=s.first++s.second++s.third
  have boxes:=previous_boxes s c j i f v
  rw [boxes] at endLive ⊢
  have size:=original_boxes_fit f.boxes v xs endLive
  have fresh (x) (hx : x∈xs) : x∉sourceRows f.boxes:=newRows x (partition ▸ mem_union_left _ (List.mem_toFinset.mpr hx))
  have eq:=tagged_after f.boxes v d xs tail.toList size fresh
  rw [List.toFinset_append,Finset.toList_toFinset,show xs.toFinset∪tail=U from partition] at eq
  exact eq

end MatchingPTAS.CausalCall
