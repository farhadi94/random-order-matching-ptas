import MatchingPTAS.ResourceNeighborScan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Stage updates and compressed suffix acceptance probabilities -/
namespace MatchingPTAS.Resources
variable {n : ℕ}

/-- Fuse eligibility filtering with accumulation. Dense candidate intervals
are never stored or materialized as intermediate lists. -/
def activeScan (keep : Fin n→Bool) (score : Fin n→ℤ) (js : List (Edge n)) : Fin n→ℤ :=
  js.foldl (fun load e => if keep e.lo && keep e.hi then offerNeighbor score load e else load) (fun _=>0)

theorem activeScan_eq (keep : Fin n→Bool) (score : Fin n→ℤ) (js : List (Edge n)) :
    activeScan keep score js = scanNeighbors score (js.filter (fun e=>keep e.lo && keep e.hi)) := by
  unfold activeScan scanNeighbors
  generalize (fun _ : Fin n=> (0:ℤ))=load
  induction js generalizing load with
  | nil => rfl
  | cons e es ih =>
    by_cases h : (keep e.lo && keep e.hi)=true
    · rw [List.foldl_cons,List.filter_cons_of_pos (p:=fun f : Edge n=> keep f.lo && keep f.hi) h,List.foldl_cons,if_pos h]
      exact ih _
    · rw [List.foldl_cons,List.filter_cons_of_neg (p:=fun f : Edge n=> keep f.lo && keep f.hi) h,if_neg h]
      exact ih _

structure Row where
  cumulative : ℚ
  exit : Option ℕ

def Row.live (row : Row) : Bool := row.exit.isNone

def survivesLoad (row : Row) (delta : ℚ) : Bool :=
  row.live && decide (row.cumulative+delta<1)

def updateRow (old : Row) (i : ℕ) (delta degree threshold : ℚ) : Row :=
  match old.exit with
  | some _ => old
  | none =>
    let acc := old.cumulative+delta
    ⟨acc,if acc<1 ∧ degree≤threshold then none else some i⟩

/-- Scores are integer numerators with a common positive normalization.
After load saturation, count only edges with two surviving endpoints
in the third interval. The returned arrays hold one load and exit ID per vertex. -/
def stageUpdate (old : Fin n→Row) (i : ℕ) (nums : Fin n→ℤ) (normal threshold : ℚ)
    (candidate degreeProbe : List (Edge n)) : Fin n→Row :=
  let Z := activeScan (fun v=>(old v).live) nums candidate
  let delta (v : Fin n) := (Z v:ℚ)*normal
  let survivors (v : Fin n) := survivesLoad (old v) (delta v)
  let counts := activeScan survivors (fun _=>1) degreeProbe
  fun v => updateRow (old v) i (delta v) (counts v) threshold

theorem stage_criteria (old : Fin n→Row) (i : ℕ) (nums : Fin n→ℤ) (normal threshold : ℚ)
    (Y D : List (Edge n)) (v : Fin n) :
    let cands := Y.filter (fun e=>(old e.lo).live && (old e.hi).live)
    let delta (u : Fin n) := (scanNeighbors nums cands u:ℚ)*normal
    let survivors (u : Fin n) := survivesLoad (old u) (delta u)
    let probe := D.filter (fun e=>survivors e.lo && survivors e.hi)
    let count := scanNeighbors (fun _ : Fin n=>1) probe v
    (stageUpdate old i nums normal threshold Y D v).live=true ↔
      (old v).live=true ∧ (old v).cumulative+delta v<1 ∧ (count:ℚ)≤threshold := by
  simp only [stageUpdate,activeScan_eq]
  unfold updateRow Row.live
  cases h : (old v).exit with
  | none => simp
  | some j => simp [h]

/-- The time-of-exit lemma also allows inputs generated adaptively from the
entire prior history; the statement is pathwise. -/
def rowHistory (delta degree thresh : ℕ→ℚ) : ℕ→Row
  | 0 => ⟨0,none⟩
  | i+1 => updateRow (rowHistory delta degree thresh i) i (delta i) (degree i) (thresh i)

theorem history_exit_lt (delta degree thresh : ℕ→ℚ) (s j : ℕ)
    (h : (rowHistory delta degree thresh s).exit=some j) : j<s := by
  induction s with
  | zero => simp [rowHistory] at h
  | succ s ih =>
    rw [rowHistory,updateRow] at h
    cases old : (rowHistory delta degree thresh s).exit with
    | some l =>
      simp [old] at h; exact (ih (old.trans (by simp [h]))).trans (Nat.lt_succ_self _)
    | none =>
      simp only [old] at h; split at h
      · contradiction
      · cases h;omega

/-- A vertex is active at stage i iff i is no later than its encoded exit
(or the end sentinel s). In particular the removal stage itself contributes. -/
theorem history_active (delta degree thresh : ℕ→ℚ) (s i : ℕ) (lim : i≤s) :
    (rowHistory delta degree thresh i).live=true ↔
      i≤(rowHistory delta degree thresh s).exit.getD s := by
  induction s with
  | zero =>
    have hi : i=0 := by omega
    subst i
    simp [rowHistory,Row.live]
  | succ s ih =>
    by_cases prev : i≤s
    · rw [ih prev]
      cases old : (rowHistory delta degree thresh s).exit with
      | some j => simp [rowHistory,updateRow,old]
      | none =>
        simp only [Option.getD_none,rowHistory,updateRow,old]
        split <;> simp [prev,show i≤s+1 by omega]
    · have eq : i=s+1 := by omega
      subst i
      cases end' : (rowHistory delta degree thresh (s+1)).exit with
      | none => simp [Row.live,end']
      | some j =>
        have small := history_exit_lt delta degree thresh _ _ end'
        simp [Row.live,end',Nat.not_le_of_lt small]

/-- The suffix needs just the two exit IDs and the shared prefix sums of stage
weights. Both terminal endpoints always trigger probability one. -/
theorem suffix_rate (δ deg threshold : Fin n→ℕ→ℚ) (a : ℕ→ℚ) (s : ℕ) (e : Edge n) :
    let state (i : ℕ) (v : Fin n) := rowHistory (δ v) (deg v) (threshold v) i
    let first := min ((state s e.lo).exit.getD s) ((state s e.hi).exit.getD s)
    (∑ i∈Finset.range s,if (state i e.lo).live && (state i e.hi).live then a i else 0) =
      ∑ i∈Finset.range (min s (first+1)),a i := by
  classical
  let state (i : ℕ) (v : Fin n) := rowHistory (δ v) (deg v) (threshold v) i
  let first := min ((state s e.lo).exit.getD s) ((state s e.hi).exit.getD s)
  have pred (i) (h : i<s) : ((state i e.lo).live && (state i e.hi).live)=true ↔ i≤first := by
    rw [Bool.and_eq_true]
    exact (and_congr (history_active _ _ _ _ _ h.le) (history_active _ _ _ _ _ h.le)).trans le_min_iff.symm
  change (∑ i∈Finset.range s,if (state i e.lo).live && (state i e.hi).live then a i else 0) =
      ∑ i∈Finset.range (min s (first+1)),a i
  rw [←Finset.sum_filter]
  congr 1
  ext i;simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
  constructor
  · rintro ⟨hs,good⟩;exact ⟨hs,Nat.lt_succ_of_le ((pred i hs).mp good)⟩
  · rintro ⟨hs,le⟩;exact ⟨hs,(pred i hs).mpr (Nat.le_of_lt_succ le)⟩

end MatchingPTAS.Resources
