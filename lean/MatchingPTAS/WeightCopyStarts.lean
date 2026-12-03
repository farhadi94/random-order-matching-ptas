import MatchingPTAS.WeightPublicParameters
import MatchingPTAS.SmallRankController

/-! Copies which are retired before EOF still consume random bits and
running time. Count every creation from the actual live-key layout, and
charge every prefix-horizon branch initialized at that creation. -/
noncomputable section
namespace MatchingPTAS.WeightBlocks
open Finset WeightSparseBank UnknownLength Resources
variable {n b : ℕ}

/-- Keys for which the physical update calls the initial distribution of
the bounded-weight machine on this arrival. -/
def freshKeys (l : Layout (Key b)) (x : Record n) :=
  (update (rules n b) l x).keys \ l.keys

theorem copy_starts (l : Layout (Key b)) (x : Record n) :
    freshKeys l x⊆hits b x ∧ (freshKeys l x).card≤b := by
  have sub : freshKeys l x⊆hits b x:=by
    intro k hk
    have h:=mem_sdiff.mp hk
    exact (mem_union.mp (mem_filter.mp h.1).1).resolve_left h.2
  exact ⟨sub,(card_le_card sub).trans <| card_image_le.trans <|
    (card_le_card (filter_subset _ _)).trans_eq (by simp)⟩

/-- Each pair gives the original arrival and block key at which a new
prefix portfolio is started. Earlier lists in this definition are used
only to describe the execution in the proof. -/
def starts (b : ℕ) (xs : List (Record n)) : Finset (Fin xs.length × Key b) :=
  univ.biUnion (fun i : Fin xs.length=>(freshKeys (shape (rules n b) (xs.take i.val)) xs[i.val]).image (fun k=>(i,k)))

theorem starts_count (xs : List (Record n)) : (starts b xs).card≤xs.length*b := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑_i : Fin xs.length,b:=sum_le_sum (fun i _=>card_image_le.trans (copy_starts _ xs[i.val]).2)
    _ = _:=by simp

theorem all_prefix_copy_cost (hb : 1<b) :
    ∃D : ℕ,∀{n : ℕ},0<n→∀h (xs : List (Record n)),xs.length≤n^2 →
    let f:=1+(1/(b:ℝ))/((b^b:ℕ):ℝ)
    let J:=bankSize n f
    ∀(bound : ℕ)(cost : (Fin xs.length × Key b)→Fin J→ℕ),
      (∀v∈starts b xs,∀j,cost v j≤bound) →
      (∑v∈starts b xs,∑j,cost v j)≤b*D*n^2*logBudget n h*bound := by
  obtain ⟨D,publicData⟩:=public_parameters b hb
  refine ⟨D,?_⟩
  intro n hn h xs size f J bound cost per
  have bank : J≤D*logBudget n h:=(publicData n h hn).2.2.2.2.1
  have each (v) (hv:v∈starts b xs) : (∑j,cost v j)≤J*bound:=by
    apply (sum_le_sum (fun i _=>per v hv i)).trans_eq
    simp
  calc
    _ ≤ (starts b xs).card*(J*bound):=by
      apply (sum_le_sum each).trans_eq
      simp
    _ ≤ (n^2*b)*((D*logBudget n h)*bound):=Nat.mul_le_mul
      ((starts_count xs).trans (Nat.mul_le_mul_right _ size)) (Nat.mul_le_mul_right _ bank)
    _ = _:=by ring

end MatchingPTAS.WeightBlocks
