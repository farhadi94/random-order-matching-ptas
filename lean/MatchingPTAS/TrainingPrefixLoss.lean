import MatchingPTAS.TrainingPrefixTail

/-! Relate prefix counts on the tape to original candidate edges, including
edges whose endpoints have already left the active set. -/
noncomputable section
namespace MatchingPTAS.SamplingDriver.TrainingTest
open Finset ClockHistory
open scoped Classical
variable (X : TrainingTest n m)

def hit (e : Fin m) : (l i : ℕ) → X.Tape l i → Prop
  | 0,_,_ => False
  | l+1,i,(w,z,t) => w e ∈ slots (X.digits i) 2 ∨ z e ∈ slots (X.digits i) 1 ∨ hit e l (i+1) t

def finalCursor : (l i : ℕ) → Cursor n → X.Tape l i → Cursor n
  | 0,_,cur,_ => cur
  | l+1,i,cur,(w,z,t) => finalCursor l (i+1) (X.successor i cur (fun e => pairMark (w e)) (fun e => degreeMark (z e))) t

theorem unread_at_end (e : Edge n) (l i : ℕ) (cur : Cursor n) (t : X.Tape l i) :
    e∈(X.finalCursor l i cur t).unread ↔ e∈cur.unread ∧ ¬X.hit (X.code e) l i t := by
  induction l generalizing i cur with
  | zero => simp [finalCursor,hit]
  | succ l ih =>
    obtain ⟨w,z,t⟩ := t
    let p := fun e => pairMark (w e)
    let q := fun e => degreeMark (z e)
    rw [finalCursor,ih]
    have first (x : Fin (X.digits i)) : pairMark x=none ↔ ¬x∈slots (X.digits i) 2 := by
      simp only [pairMark,slots,mem_filter,mem_univ,true_and]
      split_ifs <;> simp_all <;> omega
    have third (x : Fin (X.digits i)) : degreeMark x≠some false ↔ ¬x∈slots (X.digits i) 1 := by
      simp only [degreeMark,slots,mem_filter,mem_univ,true_and]
      split_ifs <;> simp_all <;> omega
    simp only [successor,advance,afterThird,beforeThird,List.mem_filter,decide_eq_true_eq,first,third,hit]
    tauto

theorem lost_le_visits (A : Finset (Fin m)) (l i : ℕ) (t : X.Tape l i) :
    (A.filter (fun e => X.hit e l i t)).card ≤ X.visits A l i t := by
  induction l generalizing i with
  | zero =>
    have empty : A.filter (fun e => X.hit e 0 i t)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      exact (mem_filter.mp he).2
    simp [empty,visits]
  | succ l ih =>
    obtain ⟨w,z,t⟩ := t
    let P := A.filter (fun e => w e∈slots (X.digits i) 2)
    let Q := A.filter (fun e => z e∈slots (X.digits i) 1)
    let R := A.filter (fun e => X.hit e l (i+1) t)
    have sub : A.filter (fun e => X.hit e (l+1) i (w,z,t)) ⊆ P ∪ Q ∪ R := by
      intro e he;obtain ⟨ha,check⟩ := mem_filter.mp he
      rcases check with h|h|h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le P Q) (ih (i+1) t)))

theorem original_losses (A : Finset (Edge n)) (l i : ℕ) (cur : Cursor n) (t : X.Tape l i)
    (unseen : A⊆cur.unread.toFinset) :
    (A \ (X.finalCursor l i cur t).unread.toFinset).card ≤ X.visits (A.map X.code) l i t := by
  have same : (A \ (X.finalCursor l i cur t).unread.toFinset).map X.code =
      (A.map X.code).filter (fun k => X.hit k l i t) := by
    ext k
    constructor
    · intro hk;obtain ⟨e,he,rfl⟩ := mem_map.mp hk;obtain ⟨ha,hf⟩ := mem_sdiff.mp he
      apply mem_filter.mpr
      exact ⟨mem_map.mpr ⟨e,ha,rfl⟩,by
        by_contra h;exact hf (List.mem_toFinset.mpr ((X.unread_at_end e l i cur t).mpr ⟨List.mem_toFinset.mp (unseen ha),h⟩))⟩
    · intro hk;obtain ⟨hm,hit⟩ := mem_filter.mp hk;obtain ⟨e,he,rfl⟩ := mem_map.mp hm
      exact mem_map.mpr ⟨e,mem_sdiff.mpr ⟨he,fun no => ((X.unread_at_end e l i cur t).mp (List.mem_toFinset.mp no)).2 hit⟩,rfl⟩
  exact (Finset.card_map _ ▸ (congrArg Finset.card same)).le.trans (X.lost_le_visits _ l i t)

end MatchingPTAS.SamplingDriver.TrainingTest
