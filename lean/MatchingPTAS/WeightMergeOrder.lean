import MatchingPTAS.WeightTaggedMerge

/-! Every reported block is itself a matching. Once all heavier blocks
have been processed, its surviving edges depend only on the set of free
vertices. Thus a decoder may enumerate a block in its physical row order. -/
namespace MatchingPTAS.WeightMerge
open Finset
variable {E V : Type} [DecidableEq E] [DecidableEq V]
variable (ends : E→Finset V)

abbrev freeOf (S : Finset E) (e : E) := ∀f∈S,Disjoint (ends e) (ends f)

theorem greedy_band (xs rest : List E) (unique : xs.Nodup) (matching : IsMatching ends xs.toFinset) :
    let S:=greedy ends rest
    greedy ends (xs++rest)=S∪xs.toFinset.filter (fun e=>freeOf ends S e) := by
  classical
  intro S
  induction xs with
  | nil=>simp [S]
  | cons a xs ih=>
    obtain ⟨fresh,nodup⟩:=List.nodup_cons.mp unique
    have sm : IsMatching ends xs.toFinset:=fun e he f hf ne=>
      matching e (by simp [he]) f (by simp [hf]) ne
    have tailEq:=ih nodup sm
    let band:=(xs.toFinset.filter (fun e=>freeOf ends S e))
    have disj (f : E) (hf : f∈band) : Disjoint (ends a) (ends f):=by
      have h: f∈xs:=List.mem_toFinset.mp (mem_filter.mp hf).1
      exact matching a (by simp) f (by simp [h]) (fun eq=>fresh (eq ▸ h))
    have test : (∀f∈S∪band,Disjoint (ends a) (ends f)) ↔ freeOf ends S a :=
      ⟨fun h f hf=>h f (mem_union_left _ hf),fun h f hf=>(mem_union.mp hf).elim (h f) (disj f)⟩
    rw [List.cons_append,greedy,tailEq,List.toFinset_cons,filter_insert]
    by_cases h : freeOf ends S a
    · rw [if_pos (test.mpr h),if_pos h,union_insert]
    · rw [if_neg (fun yes=>h (test.mp yes)),if_neg h]

theorem greedy_band_permutation {xs ys : List E} (rest : List E)
    (perm : xs.Perm ys) (nodup : xs.Nodup) (matchS : IsMatching ends xs.toFinset) :
    greedy ends (xs++rest)=greedy ends (ys++rest) := by
  have same : xs.toFinset=ys.toFinset:=by ext;simpa using perm.mem_iff
  rw [greedy_band ends xs rest nodup matchS,greedy_band ends ys rest (perm.nodup_iff.mp nodup) (same ▸ matchS),same]

end MatchingPTAS.WeightMerge
