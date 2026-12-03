import Std

/-! # Periodic cuts and positive pieces of an alternating component

The input to the cutting lemma is the comparison edges in their path order,
or in cyclic order from an arbitrary origin. A complete group consists of
`k` retained comparison edges and the following deleted edge. No properties
of the vertex representation or the edge weights enter the cutting procedure.
-/

namespace MatchingPTAS.Improvement

universe u

/-- An ordered list, cut at every `k+1`st position. -/
inductive CutPlan (α : Type u) (k : Nat) where
  | last (tail : List α) (short : tail.length ≤ k)
  | cut (block : List α) (separator : α) (full : block.length = k)
      (rest : CutPlan α k)

namespace CutPlan

def rebuild : CutPlan α k → List α
  | .last tail _ => tail
  | .cut block e _ rest => block ++ e :: rest.rebuild

def removed : CutPlan α k → List α
  | .last _ _ => []
  | .cut _ e _ rest => e :: rest.removed

def blocks : CutPlan α k → List (List α)
  | .last tail _ => [tail]
  | .cut block _ _ rest => block :: rest.blocks

/-- The input order is recovered exactly, including the deleted comparisons. -/
theorem exists_rebuilding (k : Nat) (xs : List α) :
    ∃ p : CutPlan α k, p.rebuild = xs := by
  by_cases h : xs.length ≤ k
  · exact ⟨.last xs h, rfl⟩
  · cases hd : xs.drop k with
    | nil =>
      have := List.drop_eq_nil_iff.mp hd
      omega
    | cons e tail =>
      have hlen := congrArg List.length hd
      simp only [List.length_drop, List.length_cons] at hlen
      obtain ⟨p, hp⟩ := exists_rebuilding k tail
      refine ⟨.cut (xs.take k) e (List.length_take_of_le (by omega)) p, ?_⟩
      simpa only [rebuild, hp, ← hd] using List.take_append_drop k xs
termination_by xs.length
decreasing_by
  have hdrop := congrArg List.length hd
  simp only [List.length_drop, List.length_cons] at hdrop
  omega

/-- The comparison pieces of a cut path have at most `k` edges each. -/
theorem length_le_of_mem_blocks (p : CutPlan α k) :
    ∀ b ∈ p.blocks, b.length ≤ k := by
  induction p with
  | last tail h => simpa [blocks] using h
  | cut block e full rest ih => simpa [blocks, full] using ih

/-- A wrap-around piece on a cycle uses at most two linear pieces. -/
theorem cyclic_join_length_le (p : CutPlan α k)
    {first last : List α} (hf : first ∈ p.blocks) (hl : last ∈ p.blocks) :
    (last ++ first).length ≤ 2 * k := by
  have h₁ := p.length_le_of_mem_blocks first hf
  have h₂ := p.length_le_of_mem_blocks last hl
  simp only [List.length_append]
  omega

/-- Every deletion pays for a disjoint complete group. -/
theorem deleted_count (p : CutPlan α k) :
    (k + 1) * p.removed.length ≤ p.rebuild.length := by
  induction p with
  | last => simp [removed]
  | cut block e full rest ih =>
    simp only [removed, rebuild, List.length_cons, List.length_append, full, Nat.mul_succ]
    omega

def weight (w : α → Nat) (xs : List α) : Nat := (xs.map w).sum

@[simp] theorem weight_append (w : α → Nat) (xs ys : List α) :
    weight w (xs ++ ys) = weight w xs + weight w ys := by simp [weight]

theorem weight_le_of_bounded (w : α → Nat) (xs : List α) (W : Nat)
    (hw : ∀ x ∈ xs, w x ≤ W) : weight w xs ≤ xs.length * W := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    have ht := ih (fun a ha => hw a (List.mem_cons_of_mem x ha))
    have hx := hw x (by simp)
    simpa only [weight, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      using (show w x + weight w xs ≤ xs.length * W + W by omega)

theorem removed_mem (p : CutPlan α k) {x : α} (hx : x ∈ p.removed) :
    x ∈ p.rebuild := by
  induction p with
  | last => simp [removed] at hx
  | cut block e full rest ih =>
    simp only [removed, List.mem_cons] at hx
    exact List.mem_append_right block (hx.elim (by rintro rfl; simp) (fun h => by simp [ih h]))

/-- Multiplication form of the bound "deleted weight ≤ W·length/(k+1)". -/
theorem deleted_weight (p : CutPlan α k) (w : α → Nat) (W : Nat)
    (hw : ∀ x ∈ p.rebuild, w x ≤ W) :
    (k + 1) * weight w p.removed ≤ p.rebuild.length * W := by
  calc
    (k + 1) * weight w p.removed ≤ (k + 1) * (p.removed.length * W) :=
      Nat.mul_le_mul_left _ (weight_le_of_bounded w p.removed W (fun x hx => hw x (p.removed_mem hx)))
    _ = ((k + 1) * p.removed.length) * W := (Nat.mul_assoc ..).symm
    _ ≤ p.rebuild.length * W := Nat.mul_le_mul_right _ p.deleted_count

theorem weight_partition (p : CutPlan α k) (w : α → Nat) :
    weight w p.rebuild = weight w p.removed + (p.blocks.map (weight w)).sum := by
  induction p with
  | last => simp [rebuild, removed, blocks, weight]
  | cut block e full rest ih =>
    simp only [rebuild, removed, blocks, weight_append, List.map_cons, List.sum_cons]
    have hcons (x : α) (xs : List α) : weight w (x :: xs) = w x + weight w xs := rfl
    rw [hcons, hcons, ih]
    omega

end CutPlan

/-- Incoming comparison weight and outgoing current weight of one component. -/
structure Piece where
  incoming : Nat
  outgoing : Nat
deriving DecidableEq

def positive (pieces : List Piece) : List Piece :=
  pieces.filter (fun s => decide (s.outgoing < s.incoming))

/-- Gains in all non-improving pieces can be discarded. The resulting count
is integral and every counted piece improves the integer objective by ≥1. -/
theorem incoming_le_outgoing_add_positive (pieces : List Piece) (cap : Nat)
    (hcap : ∀ s ∈ pieces, s.incoming ≤ cap) :
    (pieces.map Piece.incoming).sum ≤
      (pieces.map Piece.outgoing).sum + (positive pieces).length * cap := by
  induction pieces with
  | nil => simp [positive]
  | cons s ss ih =>
    have ht := ih (fun p hp => hcap p (List.mem_cons_of_mem s hp))
    have hs := hcap s (by simp)
    by_cases h : s.outgoing < s.incoming
    · simp only [positive, List.filter_cons, decide_eq_true h, if_true, List.length_cons,
        List.map_cons, List.sum_cons, Nat.succ_mul] at *
      omega
    · simp only [positive, List.filter_cons, decide_eq_false h, Bool.false_eq_true, if_false, List.map_cons,
        List.sum_cons] at *
      omega

/-- Counting form used after cutting one or multiple ordered components.
Common matching edges can be omitted from both total weights. -/
theorem count_of_gap (pieces : List Piece) (cap cost comparison current target : Nat)
    (hcap : ∀ s ∈ pieces, s.incoming ≤ cap)
    (hin : comparison ≤ cost + (pieces.map Piece.incoming).sum)
    (hout : (pieces.map Piece.outgoing).sum ≤ current)
    (hgap : current + cost + target ≤ comparison) :
    target ≤ (positive pieces).length * cap := by
  have := incoming_le_outgoing_add_positive pieces cap hcap
  omega

end MatchingPTAS.Improvement
