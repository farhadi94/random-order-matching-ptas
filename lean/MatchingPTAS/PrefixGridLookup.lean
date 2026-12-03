import MatchingPTAS.PrefixGridArithmetic

/-! Compute the end-of-stream branch from public rational horizons, also
when the grid contains copies that cannot finish before end of input. -/
namespace MatchingPTAS.UnknownLength
open Finset LengthGrid

def publicIndex (n K : ℕ) (f : ℚ) (m : ℕ) :=
  (((range (publicBankSize n K f)).filter (fun j => rationalLength f j≤m)).card)-1

theorem public_index_eq (n K : ℕ) (f : ℚ) (ratio : 1<f) (double : 2≤f^K)
    (m : ℕ) (length : m≤n*n) :
    publicIndex n K f m=(selectedIndex n (f:ℝ) (by exact_mod_cast ratio) m).val := by
  have hf : 1<(f:ℝ) := by exact_mod_cast ratio
  let J := bankSize n (f:ℝ)
  have positive : 0<J := Nat.succ_pos _
  have strict : StrictMono (lengthAt (f:ℝ)) := strictMono_nat_of_lt_succ (fun j => (grows _ hf j).2)
  unfold publicIndex;rw [public_size_eq n K f ratio double]
  by_cases hm : m=0
  · subst m
    have empty : ((range J).filter (fun j => rationalLength f j≤0))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro j hj
      have h := (mem_filter.mp hj).2
      rw [rational_length_eq] at h;have lo := (grows _ hf j).1;omega
    change ((range J).filter _).card-1=_
    rw [empty];simp [selectedIndex,pickIndex,positive,J,bankSize]
  · have hm' : 0<m := by omega
    let i := (completed_prefix (f:ℝ) hf m hm').choose
    have lo : lengthAt (f:ℝ) i≤m := (completed_prefix _ hf m hm').choose_spec.1
    have hi : m<lengthAt (f:ℝ) (i+1) := (completed_prefix _ hf m hm').choose_spec.2.1
    have bound := index_bound (f:ℝ) hf i (max 1 (n*n)) (lo.trans (length.trans (le_max_right _ _)))
    have mem : i<J := Nat.lt_succ_of_le (Nat.cast_le.mp (bound.trans (Nat.le_ceil _)))
    have set : ((range J).filter (fun j => rationalLength f j≤m))=range (i+1) := by
      ext j;simp only [mem_filter,mem_range,rational_length_eq]
      constructor
      · rintro ⟨_,hj⟩;by_contra! hj'
        exact (hi.trans_le (strict.monotone hj')).not_ge hj
      · intro hj
        have le : j ≤ i := Nat.lt_succ_iff.mp hj
        exact ⟨le.trans_lt mem,(strict.monotone le).trans lo⟩
    change ((range J).filter _).card-1=_
    rw [set,card_range]
    have pick : pickIndex (f:ℝ) hf m=i := dif_pos hm'
    have branch : pickIndex (f:ℝ) hf m<bankSize n (f:ℝ) := pick ▸ mem
    simp [selectedIndex,branch,pick,mem,J]

end MatchingPTAS.UnknownLength
