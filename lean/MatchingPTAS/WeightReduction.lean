import Std

/-! Deterministic weight reduction for maximum-weight matching.

Weights in one finite instance may be compared in any common positive unit.
The rounding statements also operate directly on pairs of natural numerators
and positive denominators, so do not require a common unit among input edges.
-/
namespace MatchingPTAS.WeightReduction

/-- Integer coefficient after rounding `num / den` down to a multiple of
`(baseNum / baseDen) / b`, with positive denominators supplied in theorems. -/
def roundedIndex (b num den baseNum baseDen : Nat) : Nat :=
  (b * (num * baseDen)) / (den * baseNum)

/-- Rounding down preserves at least a `1 - 1/b` fraction on an edge
above the lower boundary of its block. Both bounds are cross-multiplied. -/
theorem round_preserves (b num den baseNum baseDen : Nat) (hb : 1 ≤ b)
    (hden : 0 < den * baseNum) (hlo : den * baseNum ≤ num * baseDen) :
    (b - 1) * (num * baseDen) ≤ roundedIndex b num den baseNum baseDen * (den * baseNum) ∧
    roundedIndex b num den baseNum baseDen * (den * baseNum) ≤ b * (num * baseDen) := by
  let x := num * baseDen
  let d := den * baseNum
  change (b - 1) * x ≤ b * x / d * d ∧ b * x / d * d ≤ b * x
  have hmod : (b*x)%d < d := Nat.mod_lt _ hden
  have hid := Nat.mod_add_div (b*x) d
  rw [Nat.mul_comm d (b*x/d)] at hid
  have hbase : (b - 1) * x + x = b * x := by
    rw [← Nat.succ_mul, show (b-1).succ = b by omega]
  change d ≤ x at hlo
  exact ⟨by omega, Nat.div_mul_le_self _ _⟩

/-- The strict block upper boundary gives the promised bounded integer
range. The block has `b-1` consecutive weight classes. -/
theorem round_index_range (b num den baseNum baseDen : Nat) (hb : 1 ≤ b)
    (hden : 0 < den * baseNum) (hlo : den * baseNum ≤ num * baseDen)
    (hhi : num * baseDen < b ^ (b-1) * (den * baseNum)) :
    b ≤ roundedIndex b num den baseNum baseDen ∧ roundedIndex b num den baseNum baseDen < b ^ b := by
  unfold roundedIndex
  constructor
  · exact (Nat.le_div_iff_mul_le hden).2 (Nat.mul_le_mul_left b hlo)
  · apply (Nat.div_lt_iff_lt_mul hden).2
    calc
      b * (num * baseDen) < b * (b^(b-1) * (den*baseNum)) := Nat.mul_lt_mul_of_pos_left hhi hb
      _ = b^b * (den*baseNum) := by
        rw [← Nat.mul_assoc, Nat.mul_comm b (b^(b-1)), ← Nat.pow_succ, show (b-1).succ = b by omega]

/-- If each term has scaled weight at least `t`, their sum has the
corresponding scaled lower bound. -/
private theorem scaled_sum_lower (xs : List Nat) (k t : Nat)
    (h : ∀ x ∈ xs, t ≤ k*x) : xs.length*t ≤ k*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simpa [Nat.succ_mul, Nat.mul_add, Nat.add_comm] using Nat.add_le_add ht hx

/-- Some omitted residue costs at most one `b`th of the total,
with `b` the number of residues and `xs` their total weights. -/
theorem exists_light_residue (xs : List Nat) (hne : xs ≠ []) :
    ∃ x ∈ xs, xs.length*x ≤ xs.sum := by
  apply Classical.byContradiction
  intro h
  have hall : ∀ x ∈ xs, xs.sum + 1 ≤ xs.length*x := by
    intro x hx
    have hn : ¬xs.length*x ≤ xs.sum := fun hx' => h ⟨x,hx,hx'⟩
    omega
  have hbad := scaled_sum_lower xs xs.length (xs.sum+1) hall
  rw [Nat.mul_add, Nat.mul_one] at hbad
  have hlen := List.length_pos_iff.mpr hne
  omega

/-- With positions indexed from zero, each successive lower band is
separated by one further factor of `b`. -/
def GeometricBound (b cap : Nat) (xs : List Nat) : Prop :=
  ∀ i x, xs[i]? = some x → b^(i+1)*x ≤ cap

/-- Finite geometric charging, with no division of weights and no
infinite series. This bound holds for any number of lower bands. -/
theorem geometric_charge (b cap : Nat) (hb : 1 ≤ b) (xs : List Nat)
    (h : GeometricBound b cap xs) : (b-1)*xs.sum ≤ cap := by
  induction xs generalizing cap with
  | nil => simp
  | cons x xs ih =>
    have hx0 := h 0 x (by simp)
    have hx : x ≤ cap/b := (Nat.le_div_iff_mul_le hb).2 (by simpa [Nat.mul_comm] using hx0)
    have ht : GeometricBound b (cap/b) xs := by
      intro i y hy
      apply (Nat.le_div_iff_mul_le hb).2
      have hs := h (i+1) y (by simpa using hy)
      simpa only [Nat.pow_succ b (i+1), Nat.mul_right_comm] using hs
    have htail := ih (cap/b) ht
    calc
      (b-1)*(x::xs).sum = (b-1)*x + (b-1)*xs.sum := by simp [Nat.mul_add]
      _ ≤ (b-1)*(cap/b) + cap/b := Nat.add_le_add (Nat.mul_le_mul_left _ hx) htail
      _ = b*(cap/b) := by rw [← Nat.succ_mul, show (b-1).succ = b by omega]
      _ ≤ cap := by simpa [Nat.mul_comm] using Nat.div_mul_le_self cap b

/-- Each slot is the weight charged to one endpoint in a lower band;
zero denotes no rejected edge. Every selected edge may own one row. -/
structure BlockerRow where
  selected : Nat
  lower : List (Nat × Nat)

def BlockerRow.rejected (row : BlockerRow) : Nat :=
  (row.lower.map (fun p => p.1 + p.2)).sum

def BlockerRow.Valid (b : Nat) (row : BlockerRow) : Prop :=
  ∀ i x y, row.lower[i]? = some (x,y) →
    b^(i+1)*x ≤ row.selected ∧ b^(i+1)*y ≤ row.selected

/-- The two endpoints jointly charge at most `2/(b-1)` times the
weight of their selected edge across all lower bands. -/
theorem BlockerRow.charge (row : BlockerRow) (b : Nat) (hb : 1 ≤ b)
    (h : row.Valid b) : (b-1)*row.rejected ≤ 2*row.selected := by
  apply geometric_charge b (2*row.selected) hb
  intro i z hz
  rw [List.getElem?_map] at hz
  cases hi : row.lower[i]? with
  | none => simp [hi] at hz
  | some xy =>
    rcases xy with ⟨x,y⟩
    simp [hi] at hz
    obtain ⟨hx,hy⟩ := h i x y hi
    rw [← hz, Nat.mul_add, Nat.two_mul]
    exact Nat.add_le_add hx hy

/-- Global merge guarantee for any assignment of rejected edges to
rows satisfying the two endpoint and weight-separation conditions. -/
theorem merge_charge (rows : List BlockerRow) (b : Nat) (hb : 1 ≤ b)
    (h : ∀ row ∈ rows, row.Valid b) :
    (b-1)*(rows.map BlockerRow.rejected).sum ≤ 2*(rows.map BlockerRow.selected).sum := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have hr := row.charge b hb (h row (by simp))
    have ht := ih (fun q hq => h q (by simp [hq]))
    simpa only [List.map_cons, List.sum_cons, Nat.mul_add] using Nat.add_le_add hr ht

/-- The mass discarded at the cutoff is at most `1/b` of the heaviest
edge, if there are at most `n` comparator edges. The weights can be
scaled by any common rational denominator. -/
theorem retirement_loss (xs : List Nat) (b n heaviest : Nat) (hn : 0 < n)
    (hlen : xs.length ≤ n) (h : ∀ x ∈ xs, n*(b*x) ≤ heaviest) :
    b*xs.sum ≤ heaviest := by
  have upper (ys : List Nat) (hy : ∀ x ∈ ys, n*(b*x) ≤ heaviest) :
      n*(b*ys.sum) ≤ ys.length*heaviest := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      have hx := hy x (by simp)
      have ht := ih (fun y hmem => hy y (by simp [hmem]))
      simpa [Nat.succ_mul, Nat.mul_add, Nat.add_comm] using Nat.add_le_add ht hx
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (upper xs h) (Nat.mul_le_mul_right _ hlen)) hn

/-- Combining the paper's losses suffices even when the individual
block outputs, before merging, together exceed the full optimum. -/
theorem combined_loss (b opt live rounded merged rejected : Nat)
    (hb : 3 ≤ b) (hfeasible : merged ≤ opt)
    (hlive : b*opt ≤ b*live + 2*opt)
    (hround : b*live ≤ b*rounded + opt)
    (hblocks : b*rounded ≤ b*(merged+rejected) + 5*opt)
    (hmerge : (b-1)*rejected ≤ 2*merged) :
    b*opt ≤ b*merged + 11*opt := by
  have htwo : 2 ≤ b-1 := by omega
  have hr2 := Nat.le_trans (Nat.mul_le_mul_right rejected htwo) hmerge
  have hr : rejected ≤ merged := by omega
  have hb' : 1 ≤ b := by omega
  have hid : (b-1)*rejected + rejected = b*rejected := by
    rw [← Nat.succ_mul, show (b-1).succ = b by omega]
  rw [Nat.mul_add] at hblocks
  omega

end MatchingPTAS.WeightReduction
