import MatchingPTAS.CausalProspectiveRows
import MatchingPTAS.CausalCommandPlan

/-! Splitting the actual commands at a group boundary preserves all
previously frozen rules, independently of the random interval sizes. -/
namespace MatchingPTAS.CausalCall
open Resources
variable {n k cap b : ℕ}

def laterWindows (I D : ℕ) (N : Fin k→ℕ) (skip : ℕ) :=
  ((List.finRange k).drop skip).flatMap (groupWindows I D N)

theorem split_windows (I D : ℕ) (N : Fin k→ℕ) (skip : ℕ) :
    windows I D N=((List.finRange k).take skip).flatMap (groupWindows I D N)++laterWindows I D N skip := by
  simp [windows,laterWindows,←List.flatMap_append]

private theorem later_group (skip : ℕ) (g : Fin k) (h : g∈(List.finRange k).drop skip) : skip≤g.val := by
  obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp h
  have nat:=congrArg Fin.val eq
  simp only [List.getElem_drop,List.getElem_finRange,Fin.val_cast] at nat
  omega

private theorem group_freeze (I D : ℕ) (N : Fin k→ℕ) (g : Fin k) (w : Window k) (hw : w∈groupWindows I D N g) :
    ∀j,freezer w=some j→j=g := by
  intro j eq
  unfold groupWindows at hw
  split at hw
  · simp at hw
  split at hw
  · simp at hw;subst w;simp [freezer] at eq
  · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with (rfl|hw)|rfl
    · simp [freezer] at eq
    · obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> simp [freezer] at eq
    · simpa [freezer] using eq.symm

theorem freezes_later (I D : ℕ) (N : Fin k→ℕ) (skip : ℕ) (w : Window k) (hw : w∈laterWindows I D N skip)
    (j : Fin k) (atJ : freezer w=some j) : skip≤j.val := by
  obtain ⟨g,hg,ww⟩:=List.mem_flatMap.mp hw
  rw [group_freeze I D N g w ww j atJ]
  exact later_group skip g hg

theorem old_rules_frozen (c : CopyCode n k cap b) (I D : ℕ) (N : Fin k→ℕ)
    (skip cut : ℕ) (old : ∀j : Fin k,j.val<cut → (c.group j).val<skip)
    (p : List (Window k×ℕ)) (timeline : ∀w∈p.map Prod.fst,w∈laterWindows I D N skip) (xs : List (Record n)) :
    ∀op∈blockTrace p xs,preservesPrefix c cut op := by
  induction p generalizing xs with
  | nil=>
    intro op hit
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp hit
    trivial
  | cons a p ih=>
    obtain ⟨w,z⟩:=a
    intro op hit
    simp only [blockTrace,List.mem_cons,List.mem_append] at hit
    rcases hit with (rfl|arrival)|tail
    · intro j hj h
      exact (not_lt_of_ge (freezes_later I D N skip w (timeline w List.mem_cons_self) (c.group j) h)) (old j hj)
    · obtain ⟨_,_,rfl⟩:=List.mem_map.mp arrival
      trivial
    · exact ih (fun v hv=>timeline v (List.mem_cons_of_mem _ hv)) _ _ tail

private theorem rows_append (a b : List (Op (Window k) (Record n))) :
    offeredRows (a++b)=offeredRows a++offeredRows b := by
  induction a with
  | nil=>rfl
  | cons op ops ih=>cases op <;> simp only [List.cons_append,offeredRows,ih]

private theorem rows_arrivals (label : Option (Window k)) (xs : List (Record n)) :
    offeredRows (xs.map (.arrival label))=xs := by induction xs <;> simp_all [offeredRows]

theorem remaining_originals (p : List (Window k×ℕ)) (xs : List (Record n)) :
    offeredRows (blockTrace p xs)=xs := by
  induction p generalizing xs with
  | nil=>exact rows_arrivals _ _
  | cons z p ih=>cases z;simp only [blockTrace,offeredRows,rows_append,rows_arrivals,ih,List.take_append_drop]

theorem before_group (D : ℕ) (c : CopyCode n k cap b) (grouped : c.group=startSlot D) (cut : ℕ)
    (j : Fin k) (before : j.val<cut) : (c.group j).val<cut := by
  rw [grouped];exact (Nat.div_mul_le_self _ _).trans_lt before

theorem after_own_freeze (D : ℕ) (c : CopyCode n k cap b) (grouped : c.group=startSlot D)
    (slot j : Fin k) (keep : j.val<slot.val+1) : (c.group j).val<(c.group slot).val+1 := by
  rw [grouped]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega : j.val≤slot.val)))

end MatchingPTAS.CausalCall
