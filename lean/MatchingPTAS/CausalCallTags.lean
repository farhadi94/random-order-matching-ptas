import MatchingPTAS.CausalCallController

/-! A subgraph described by arbitrary previously trained tag predicates
keeps its identity as more original records arrive. A reference that
requires at least one old tag can always be recovered from memory later.
No monotonicity of the tag predicate is necessary. -/
namespace MatchingPTAS.CausalCall
open Finset Resources
variable {n k cap : ℕ}

def bankOf (b : Vector (Box (Record n) cap) k) : Bank n k cap := fun j=>b[j.val]
def votesOf (f : Record n→Vector Bool k) (j : Fin k) (x : Record n) : Bool := (f x)[j.val]
def advance (b : Vector (Box (Record n) cap) k) (f : Record n→Vector Bool k) (q : List (Record n)) :=
  q.foldl (fun b x=>saveVotes b (f x) x) b

theorem advance_as_bank (b : Vector (Box (Record n) cap) k) (f : Record n→Vector Bool k)
    (q : List (Record n)) :
    bankOf (advance b f q)=q.foldl (bankWrite (fun _=>votesOf f)) (bankOf b) := by
  induction q generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply (ih (saveVotes b (f x) x)).trans
    congr 1
    funext j
    cases hit : (f x)[j.val] <;> simp [bankOf,saveVotes,bankWrite,votesOf,hit]

theorem advanced_mem (b : Vector (Box (Record n) cap) k) (f : Record n→Vector Bool k)
    (q : List (Record n)) (space : fits (votesOf f) (bankOf b) q) (i : Fin k) (x : Record n) :
    x∈((advance b f q)[i.val]).rows ↔ x∈b[i.val].rows ∨ x∈q ∧ (f x)[i.val] := by
  have eq := frozen_copy_records (votesOf f) q (bankOf b) space i
  rw [←advance_as_bank] at eq
  simpa only [bankOf,votesOf,List.mem_toFinset,mem_union,List.mem_filter] using Finset.ext_iff.mp eq x

theorem exact_mask_prefix (b : Vector (Box (Record n) cap) k) (f : Record n→Vector Bool k)
    (q : List (Record n)) (space : fits (votesOf f) (bankOf b) q)
    (fresh : ∀x∈q,x∉sourceRows b)
    (ref : Vector Bool k→Record n→Bool) (stored : ∀ x,ref (f x) x → ∃i : Fin k,(f x)[i.val]) :
    (maskRows (advance b f q) ref).toFinset =
      (maskRows b ref).toFinset ∪ q.toFinset.filter (fun x=>ref (f x) x) := by
  ext x
  simp only [maskRows,List.mem_toFinset,List.mem_filter,mem_union,mem_filter]
  by_cases h : x∈q
  · have unseen := fresh x h
    have off (j : Fin k) : x∉b[j.val].rows := fun hx=>unseen ((sourceRows_iff _ _).mpr ⟨j,hx⟩)
    have eq : knownTags (advance b f q) x=f x := by
      apply Vector.ext;intro j hj
      simp only [knownTags,Vector.getElem_ofFn]
      simp only [advanced_mem b f q space ⟨j,hj⟩ x,off ⟨j,hj⟩,h,false_or,true_and]
      simp
    have src : x∈sourceRows (advance b f q) ↔ ∃j : Fin k,(f x)[j.val] := by
      rw [sourceRows_iff];apply exists_congr;intro j;simp [advanced_mem b f q space j x,h,off j]
    rw [eq,src]
    simp only [unseen,false_and,false_or,h,true_and]
    exact ⟨And.right,fun bool=>⟨stored x bool,bool⟩⟩
  · have eq : knownTags (advance b f q) x=knownTags b x := by
      apply Vector.ext;intro j hj
      simp only [knownTags,Vector.getElem_ofFn]
      simp [advanced_mem b f q space ⟨j,hj⟩ x,h]
    have src : x∈sourceRows (advance b f q) ↔ x∈sourceRows b := by
      rw [sourceRows_iff,sourceRows_iff];apply exists_congr;intro j;simp [advanced_mem b f q space j x,h]
    simp [eq,src,h]

theorem exact_mask_full (b : Vector (Box (Record n) cap) k) (f : Record n→Vector Bool k)
    (q tail : List (Record n)) (space : fits (votesOf f) (bankOf b) q) (fresh : ∀x∈q,x∉sourceRows b)
    (ref : Vector Bool k→Record n→Bool) (stored : ∀ x,ref (f x) x → ∃i : Fin k,(f x)[i.val]) :
    (maskRows (advance b f q) ref).toFinset ∪ tail.toFinset.filter (fun x=>ref (f x) x)=
      (maskRows b ref).toFinset ∪ (q++tail).toFinset.filter (fun x=>ref (f x) x) := by
  rw [exact_mask_prefix b f q space fresh ref stored]
  ext x;simp only [mem_union,mem_filter,List.mem_toFinset,List.mem_append];tauto

end MatchingPTAS.CausalCall
