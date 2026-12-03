import MatchingPTAS.SamplingMasking
import MatchingPTAS.SamplingHistoryUnion

/-! # Online bounded archive of original edges

Only the arrival being processed is queried for its coin. Reaching the cap
discards the copy permanently.
-/
namespace MatchingPTAS.Sampling
open Finset LoadTransfer
variable {E : Type*} [DecidableEq E]

def capArchive (L : ℕ) (s : Finset E) : Option (Finset E) := if s.card<L then some s else none

def addArrival (L : ℕ) (keep : E → Bool) (s : Option (Finset E)) (e : E) : Option (Finset E) :=
  match s with
  | none => none
  | some a => if keep e then capArchive L (insert e a) else some a

theorem add_capped (L : ℕ) (keep : E → Bool) (s : Finset E) (e : E) :
    addArrival L keep (capArchive L s) e = capArchive L (if keep e then insert e s else s) := by
  by_cases hs : s.card<L <;> cases h : keep e
  · simp [capArchive,hs,h,addArrival]
  · simp [capArchive,hs,h,addArrival]
  · simp [capArchive,hs,h,addArrival]
  · have hh : ¬(insert e s).card<L := by have := Finset.card_le_card (Finset.subset_insert e s); omega
    simp [capArchive,hs,hh,h,addArrival]

theorem fold_capped (L : ℕ) (keep : E → Bool) (xs : List E) (s : Finset E) :
    xs.foldl (addArrival L keep) (capArchive L s) = capArchive L (s ∪ xs.toFinset.filter (fun e => keep e)) := by
  induction xs generalizing s with
  | nil => simp
  | cons e xs ih =>
    rw [List.foldl_cons,add_capped,ih,List.toFinset_cons]
    cases h : keep e <;> simp [h,Finset.filter_insert,Finset.insert_union,Finset.union_insert]

def archiveFromStream (L : ℕ) (keep : E → Bool) (xs : List E) : Finset E :=
  (xs.foldl (addArrival L keep) (capArchive L ∅)).getD ∅

theorem archive_exact (L : ℕ) (keep : E → Bool) (xs : List E) :
    archiveFromStream L keep xs = if (xs.toFinset.filter (fun e => keep e)).card < L then xs.toFinset.filter (fun e => keep e) else ∅ := by
  unfold archiveFromStream; rw [fold_capped,Finset.empty_union]; unfold capArchive; split <;> rfl

theorem archive_physical_and_bounded (L : ℕ) (keep : E → Bool) (xs : List E) :
    archiveFromStream L keep xs ⊆ xs.toFinset ∧ (archiveFromStream L keep xs).card ≤ L := by
  rw [archive_exact]; split
  · exact ⟨Finset.filter_subset _ _,by omega⟩
  · simp

noncomputable section
variable {n : ℕ}

/-- On a physical suffix stream, failure of the returned bounded graph can
only occur through a failed rank in its uncapped induced graph or through
overflow of the same physical hash. -/
theorem returned_failure (xs : List (Edge n)) (F : Finset (Fin n)) (L : ℕ) (p : Edge n → ℚ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (cut : ℚ) (r s : ℝ)
    (rank : ((mean p (fun z => if archiveRank (fun e => z e && decide (e ∈ internalEdges xs.toFinset F)) ≤ cut then 1 else 0):ℚ):ℝ) ≤ r)
    (space : ((mean p (fun z => if L ≤ acceptedCount z then 1 else 0):ℚ):ℝ) ≤ s) :
    ((mean p (fun z => if optimumWeight (internalEdges (archiveFromStream L z xs) F) (fun _ => 1) ≤ cut then 1 else 0):ℚ):ℝ) ≤ r+s := by
  classical
  let bad (z : Edge n → Bool) := archiveRank (fun e => z e && decide (e ∈ internalEdges xs.toFinset F)) ≤ cut
  have per (z : Edge n → Bool) : (if optimumWeight (internalEdges (archiveFromStream L z xs) F) (fun _ => 1) ≤ cut then (1:ℚ) else 0) ≤
      (if bad z ∨ L ≤ acceptedCount z then 1 else 0) := by
    by_cases hc : L ≤ acceptedCount z
    · simp [hc]; split <;> norm_num
    · have sz : (xs.toFinset.filter (fun e => z e)).card < L := lt_of_le_of_lt (Finset.card_le_card (show xs.toFinset.filter (fun e => z e) ⊆ univ.filter (fun e => z e) from fun e h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)) (Nat.lt_of_not_ge hc)
      have eq : selected (fun e => z e && decide (e ∈ internalEdges xs.toFinset F)) = internalEdges (archiveFromStream L z xs) F := by
        rw [archive_exact,if_pos sz]; ext e; simp [selected,internalEdges]; tauto
      have ev : bad z ↔ optimumWeight (internalEdges (archiveFromStream L z xs) F) (fun _ => 1) ≤ cut := by simp [bad,archiveRank,eq]
      simp [hc,ev]
  apply le_trans _ (same_hash_union p hp L bad r s rank space)
  exact Rat.cast_le.mpr (mean_mono p hp per)


/-- The hard streaming cap may be a function of n, while the analysis proves
a much smaller rank-dependent size bound K. Accuracy and size hold together
for the same returned original edges. -/
theorem returned_raw_failure (xs : List (Edge n)) (F : Finset (Fin n)) (hard K : ℕ) (fits : K ≤ hard)
    (p : Edge n → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (cut : ℚ) (r s : ℝ)
    (rank : ((mean p (fun z => if archiveRank (fun e => z e && decide (e ∈ internalEdges xs.toFinset F)) ≤ cut then 1 else 0):ℚ):ℝ) ≤ r)
    (space : ((mean p (fun z => if K ≤ acceptedCount z then 1 else 0):ℚ):ℝ) ≤ s) :
    ((mean p (fun z => if optimumWeight (internalEdges (archiveFromStream hard z xs) F) (fun _ => 1) ≤ cut ∨
      K ≤ (xs.toFinset.filter (fun e => z e)).card ∨ K ≤ (archiveFromStream hard z xs).card then 1 else 0):ℚ):ℝ) ≤ r+s := by
  classical
  let bad (z : Edge n → Bool) := archiveRank (fun e => z e && decide (e ∈ internalEdges xs.toFinset F)) ≤ cut
  have per (z : Edge n → Bool) : (if optimumWeight (internalEdges (archiveFromStream hard z xs) F) (fun _ => 1) ≤ cut ∨
       K ≤ (xs.toFinset.filter (fun e => z e)).card ∨ K ≤ (archiveFromStream hard z xs).card then (1:ℚ) else 0) ≤ (if bad z ∨ K ≤ acceptedCount z then 1 else 0) := by
    by_cases hc : K ≤ acceptedCount z
    · simp only [hc,or_true,if_true]; split <;> norm_num
    · have sz : (xs.toFinset.filter (fun e => z e)).card < K := lt_of_le_of_lt (Finset.card_le_card
          (show xs.toFinset.filter (fun e => z e) ⊆ univ.filter (fun e => z e) from fun e h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)) (Nat.lt_of_not_ge hc)
      have ok : archiveFromStream hard z xs = xs.toFinset.filter (fun e => z e) := by rw [archive_exact,if_pos (sz.trans_le fits)]
      have small : ¬K ≤ (archiveFromStream hard z xs).card := by rw [ok]; omega
      have eq : selected (fun e => z e && decide (e ∈ internalEdges xs.toFinset F)) = internalEdges (archiveFromStream hard z xs) F := by
        rw [ok]; ext e; simp [selected,internalEdges]; tauto
      have ev : bad z ↔ optimumWeight (internalEdges (archiveFromStream hard z xs) F) (fun _ => 1) ≤ cut := by simp [bad,archiveRank,eq]
      simp [hc,ev,small,Nat.not_le.mpr sz]
  apply le_trans _ (same_hash_union p hp K bad r s rank space)
  exact Rat.cast_le.mpr (mean_mono p hp per)

theorem returned_joint_failure (xs : List (Edge n)) (F : Finset (Fin n)) (hard K : ℕ) (fits : K ≤ hard)
    (p : Edge n → ℚ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (cut : ℚ) (r s : ℝ)
    (rank : ((mean p (fun z => if archiveRank (fun e => z e && decide (e ∈ internalEdges xs.toFinset F)) ≤ cut then 1 else 0):ℚ):ℝ) ≤ r)
    (space : ((mean p (fun z => if K ≤ acceptedCount z then 1 else 0):ℚ):ℝ) ≤ s) :
    ((mean p (fun z => if optimumWeight (internalEdges (archiveFromStream hard z xs) F) (fun _ => 1) ≤ cut ∨
      K ≤ (archiveFromStream hard z xs).card then 1 else 0):ℚ):ℝ) ≤ r+s := by
  apply le_trans _ (returned_raw_failure xs F hard K fits p hp cut r s rank space)
  apply Rat.cast_le.mpr; apply mean_mono p hp
  intro z; split_ifs <;> grind

theorem returned_eq_nominal_of_small (xs : List (Edge n)) (z : Edge n → Bool) (hard K : ℕ)
    (fits : K ≤ hard) (rawSmall : (xs.toFinset.filter (fun e => z e)).card < K) :
    archiveFromStream hard z xs = xs.toFinset.filter (fun e => z e) := by
  rw [archive_exact,if_pos (rawSmall.trans_le fits)]

end
end MatchingPTAS.Sampling
