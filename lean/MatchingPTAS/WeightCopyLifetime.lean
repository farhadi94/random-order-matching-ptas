import MatchingPTAS.WeightCopyStarts

/-! A block starts at its first eligible input record and cannot be
restarted after retirement. This applies to all input prefixes, regardless
of their eventual weights and regardless of the random choices of children. -/
namespace MatchingPTAS.WeightBlocks
open Finset WeightSparseBank UnknownLength
variable {n b : ℕ}

theorem first_key (q : List (Record n)) (x : Record n) (k : Key b) :
    let old:=shape (rules n b) q
    let next:=update (rules n b) old x
    k∈freshKeys old x ↔ k∈hits b x ∧ (rules n b).enabled next.maximum k ∧ ∀y∈q,k∉hits b y := by
  intro old next
  constructor
  · intro hk
    obtain ⟨now,missing⟩:=mem_sdiff.mp hk
    have enabled : (rules n b).enabled next.maximum k:=(mem_filter.mp now).2
    have was:=(rules n b).earlier old.maximum next.maximum (le_max_left _ _) k enabled
    exact ⟨(copy_starts old x).1 hk,enabled,fun y hy hit=>missing ((live_spec q k).2 ⟨was,y,hy,hit⟩)⟩
  · rintro ⟨hit,on,first⟩
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨mem_union_right _ hit,on⟩,?_⟩
    intro oldKey
    obtain ⟨y,seen,hy⟩:=((live_spec q k).mp oldKey).2
    exact first y seen hy

theorem unique_birth (xs : List (Record n)) (i j : Fin xs.length) (k : Key b)
    (left : k∈freshKeys (shape (rules n b) (xs.take i.val)) xs[i.val])
    (right : k∈freshKeys (shape (rules n b) (xs.take j.val)) xs[j.val]) : i=j := by
  have first (u v : Fin xs.length) (small : u<v)
      (hu : k∈freshKeys (shape (rules n b) (xs.take u.val)) xs[u.val])
      (hv : k∈freshKeys (shape (rules n b) (xs.take v.val)) xs[v.val]) : False:=by
    have seen : xs[u.val]∈xs.take v.val:=by
      apply List.mem_iff_getElem.mpr
      have h : u.val<(xs.take v.val).length:=by simpa only [List.length_take,Nat.min_eq_left v.isLt.le] using (show u.val<v.val from small)
      exact ⟨u.val,h,by simp⟩
    exact ((first_key _ _ _).mp hv).2.2 _ seen ((first_key _ _ _).mp hu).1
  exact le_antisymm (le_of_not_gt (fun lt=>first j i lt right left)) (le_of_not_gt (fun lt=>first i j lt left right))

/-- Each key live after an arrival belongs to exactly one earlier creation.
This includes keys dropped before the final report. -/
theorem birth_of_live (xs : List (Record n)) (k : Key b) (i : Fin xs.length)
    (live : k∈(shape (rules n b) (xs.take (i.val+1))).keys) :
    ∃! u : Fin xs.length,u ≤ i ∧ k∈freshKeys (shape (rules n b) (xs.take u.val)) xs[u.val] := by
  have aux (j : ℕ) (lim : j≤xs.length) (on : k∈(shape (rules n b) (xs.take j)).keys) :
      ∃u : Fin xs.length,u.val<j ∧ k∈freshKeys (shape (rules n b) (xs.take u.val)) xs[u.val] := by
    induction j with
    | zero=>simp [shape] at on
    | succ j ih=>
      have fit : j<xs.length:=lim
      by_cases prev : k∈(shape (rules n b) (xs.take j)).keys
      · obtain ⟨u,lt,h⟩:=ih fit.le prev
        exact ⟨u,Nat.lt_succ_of_lt lt,h⟩
      · rw [List.take_succ_eq_append_getElem fit,shape_append] at on
        exact ⟨⟨j,fit⟩,Nat.lt_succ_self _,mem_sdiff.mpr ⟨on,prev⟩⟩
  obtain ⟨u,earlier,h⟩:=aux (i.val+1) i.isLt live
  exact ⟨u,⟨Nat.le_of_lt_succ earlier,h⟩,fun v hv=>unique_birth xs v u k hv.2 h⟩

end MatchingPTAS.WeightBlocks
