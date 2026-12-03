import MatchingPTAS.CausalCallArchive

/-! Activate new boxes only after observing the training prefix. Existing
boxes still receive qualifying records during training. New boxes see the
remainder of the original permutation, never a second pass. -/
namespace MatchingPTAS.CausalCall
open Finset UnknownLength Resources
variable {n k j cap : ℕ}

def joinedBank (b : Bank n k cap) (c : Bank n j cap) : Bank n (k+j) cap :=
  Fin.addCases b c

theorem joined_retained (b : Bank n k cap) (c : Bank n j cap) :
    (retained (joinedBank b c)).toFinset=(retained b).toFinset ∪ (retained c).toFinset := by
  ext x
  rw [retained_mem,mem_union,retained_mem,retained_mem]
  constructor
  · rintro ⟨t,h⟩
    refine Fin.addCases (motive:=fun t => x ∈ ((joinedBank b c) t).rows →
      (∃ i,x∈(b i).rows) ∨ (∃ i,x∈(c i).rows)) ?_ ?_ t h
    · intro i hi;exact Or.inl ⟨i,by simpa [joinedBank] using hi⟩
    · intro i hi;exact Or.inr ⟨i,by simpa [joinedBank] using hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨Fin.castAdd _ i,by simpa [joinedBank] using hi⟩
    · exact ⟨Fin.natAdd _ i,by simpa [joinedBank] using hi⟩

def newRule (f : Fin k → Record n → Bool) (test : Fin j → Record n → Bool)
    (stamp : Fin j → Record n → Bool) (i : Fin j) (x : Record n) : Bool :=
  !futureHit f x && test i x && stamp i x

def afterCall (b : Bank n k cap) (f : Fin k → Record n → Bool) (train tail : List (Record n))
    (test stamp : Fin j → Record n → Bool) : Bank n (k+j) cap :=
  let old := (train++tail).foldl (bankWrite (fun _ => f)) b
  let fresh := tail.foldl (bankWrite (fun _ => newRule f test stamp)) (emptyBank n j cap)
  joinedBank old fresh

/-- A single chronological fold during training and one more over its
disjoint tail. No tail record needs to be copied or inspected twice. -/
def pairedWrite (f : Fin k → Record n → Bool) (g : Fin j → Record n → Bool)
    (s : Bank n k cap × Bank n j cap) (x : Record n) : Bank n k cap × Bank n j cap :=
  (bankWrite (fun _ => f) s.1 x,bankWrite (fun _ => g) s.2 x)

theorem stream_after_call (b : Bank n k cap) (f : Fin k → Record n → Bool) (train tail : List (Record n))
    (test stamp : Fin j → Record n → Bool) :
    let old := train.foldl (bankWrite (fun _ => f)) b
    let s := tail.foldl (pairedWrite f (newRule f test stamp)) (old,emptyBank n j cap)
    joinedBank s.1 s.2=afterCall b f train tail test stamp := by
  have pair (A : Bank n k cap) (B : Bank n j cap) :
      tail.foldl (pairedWrite f (newRule f test stamp)) (A,B)=
      (tail.foldl (bankWrite (fun _ => f)) A,
       tail.foldl (bankWrite (fun _ => newRule f test stamp)) B) := by
    induction tail generalizing A B with
    | nil => rfl
    | cons x xs ih => exact ih _ _
  simp [pair,afterCall,List.foldl_append]

theorem after_call_exact (b : Bank n k cap) (f : Fin k → Record n → Bool) (train tail : List (Record n))
    (test stamp : Fin j → Record n → Bool)
    (fitsOld : fits f b (train++tail)) (fitsNew : fits (newRule f test stamp) (emptyBank n j cap) tail) :
    (retained (afterCall b f train tail test stamp)).toFinset =
      referenceRecords b f (train++tail).toFinset ∪
      tail.toFinset.filter (fun x => ∃ i, ¬futureHit f x ∧ test i x ∧ stamp i x) := by
  classical
  unfold afterCall
  rw [joined_retained,frozen_archive f _ b fitsOld,frozen_archive _ _ _ fitsNew]
  congr 1
  have empty : (retained (emptyBank n j cap)).toFinset=∅ := by
    ext x;rw [retained_mem];simp [emptyBank,Box.rows]
  unfold referenceRecords
  rw [empty,empty_union]
  ext x
  unfold acceptIn
  rw [mem_filter,mem_filter,future_hit]
  simp [newRule,and_assoc]

def routed (f : Fin k → Record n → Bool) (test : Record n → Bool) (tail : List (Record n)) :=
  tail.filter (fun x => !futureHit f x && test x)

/-- The hit in one new slot is computed on exactly its routed original
suffix. It remains an actual subset of the new bank even if another box
overflows. -/
theorem new_slot (b : Bank n k cap) (f : Fin k → Record n → Bool) (train tail : List (Record n))
    (test stamp : Fin j → Record n → Bool) (i : Fin j) :
    let xs := (routed f (test i) tail).filter (stamp i)
    let slot := xs.foldl Box.offer (.live [] (by simp) : Box (Record n) cap)
    (afterCall b f train tail test stamp) (Fin.natAdd k i)=slot ∧
      slot.rows.toFinset ⊆ (retained (afterCall b f train tail test stamp)).toFinset := by
  dsimp only
  have filt : (tail.filter (newRule f test stamp i))=(routed f (test i) tail).filter (stamp i) := by
    rw [routed,List.filter_filter]
    congr 1
    funext x
    simp [newRule,Bool.and_comm,Bool.and_left_comm]
  have eq : (afterCall b f train tail test stamp) (Fin.natAdd k i)=
      ((routed f (test i) tail).filter (stamp i)).foldl Box.offer
        (.live [] (by simp) : Box (Record n) cap) := by
    simp only [afterCall,joinedBank,Fin.addCases_right,frozen_box,filt]
    rfl
  refine ⟨eq,?_⟩
  intro x hx
  apply (retained_mem _ _).2
  exact ⟨Fin.natAdd k i,by rwa [eq,←List.mem_toFinset]⟩

end MatchingPTAS.CausalCall
