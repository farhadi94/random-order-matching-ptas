import MatchingPTAS.SamplingTapeFinalCursor
import MatchingPTAS.TrainingPrefixUnion

/-! # The same original suffix in the clock estimate and the matching bound -/
noncomputable section
namespace MatchingPTAS.SamplingDriver.TrainingTest
open Finset LoadTransfer Concentration ClockHistory
variable {n m : ℕ} (X : TrainingTest n m)

theorem prefix_each_stage (sel : ℕ → Cursor n → Finset (Edge n)) (L : ℕ → Cursor n → ℕ)
    (l i : ℕ) (t : X.Tape l i) (cur : ℕ → Cursor n) (p q : ℕ → Fin m → Option Bool)
    (steps : ∀ k,cur (k+1)=X.successor k (cur k) (p k) (q k))
    (reads : ∀ k<l,(p (i+k),q (i+k))=X.marks l i t k)
    (pass : ¬X.prefixDeviates sel L l i (cur i) t) :
    ∀ k<l, ((sel (i+k) (cur (i+k)) ∩ (cur (i+k)).unread.toFinset) \ (cur (i+l)).unread.toFinset).card < L (i+k) (cur (i+k)) := by
  induction l generalizing i with
  | zero => intro k hk;omega
  | succ l ih =>
    obtain ⟨w,z,t⟩ := t
    let a := fun e=>pairMark (w e)
    let b := fun e=>degreeMark (z e)
    have head := reads 0 (by omega)
    change (p i,q i)=(a,b) at head
    have hp : p i=a := congrArg Prod.fst head
    have hq : q i=b := congrArg Prod.snd head
    have tail (k : ℕ) (hk : k<l) : (p (i+1+k),q (i+1+k))=X.marks l (i+1) t k := by
      simpa only [marks,show i+1+k=i+(k+1) by omega] using reads (k+1) (by omega)
    have next : ¬X.prefixDeviates sel L l (i+1) (cur (i+1)) t := by
      rw [steps i,hp,hq];intro bad;exact pass (Or.inr bad)
    intro k hk
    cases k with
    | zero =>
      have first : ¬X.prefixFault sel L (l+1) i (cur i) (w,z,t) := fun h=>pass (Or.inl h)
      unfold prefixFault at first
      rw [X.finalCursor_marks (l+1) i (w,z,t) cur p q steps reads] at first
      exact lt_of_not_ge first
    | succ k =>
      have h := ih (i+1) t tail next k (by omega)
      simpa only [show i+1+k=i+(k+1) by omega,show i+1+l=i+(l+1) by omega] using h

end MatchingPTAS.SamplingDriver.TrainingTest

namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver
variable {n m : ℕ}

def coreEdges (C : Finset (Fin n)) (i : ℕ) (u : Cursor n) := internalEdges (TrainingTest.liveGraph i u) C
def clockThreshold (sel : ℕ → Cursor n → Finset (Edge n)) (α slack : ℝ) (i : ℕ) (u : Cursor n) :=
  ⌈2*((sel i u ∩ u.unread.toFinset).card:ℝ)*α+slack⌉₊

/-- The absence of the future-loss test gives the full per-stage counts as
real inequalities without an extra ceiling cost. -/
theorem future_counts (X : TrainingTest n m) (S : ℕ) (t : X.Tape S 0) (xs : List (Edge n))
    (C : Finset (Fin n)) (α slack : ℝ) (hn : 0≤α)
    (pass : ¬X.prefixDeviates (coreEdges C) (clockThreshold (coreEdges C) α slack) S 0 ⟨initial n,xs⟩ t) :
    let y := tapeData X S t xs
    ∀ i<S, ((internalEdges (stage y.cfg S (y.input S) y.R i) C \ (y.input S).suffix.toFinset).card:ℝ)≤
      4*α*(internalEdges (stage y.cfg S (y.input S) y.R i) C).card+slack := by
  intro y i hi
  have h := X.prefix_each_stage (coreEdges C) (clockThreshold (coreEdges C) α slack) S 0 t y.cur y.pair y.third
    (fun _=>rfl) (by intro k _;simp only [Nat.zero_add];rfl) pass i hi
  have simpl : coreEdges C i (y.cur i) ∩ (y.cur i).unread.toFinset = coreEdges C i (y.cur i) :=
    inter_eq_left.mpr ((filter_subset _ _).trans (filter_subset _ _))
  simp only [Nat.zero_add,clockThreshold,simpl] at h
  have b := (Nat.lt_ceil.mp h).le
  rw [y.live S i hi.le]
  change (((coreEdges C i (y.cur i)) \ (y.cur S).unread.toFinset).card:ℝ)≤4*α*(coreEdges C i (y.cur i)).card+slack
  nlinarith only [b,mul_nonneg hn (Nat.cast_nonneg ((coreEdges C i (y.cur i)).card) : (0:ℝ)≤_)]

/-- Bound losses during the training stages for the portion of the fixed
comparison still present when training begins. -/
theorem comparison_after_start (X : TrainingTest n m) (S : ℕ) (t : X.Tape S 0) (xs : List (Edge n))
    (Q : Finset (Edge n)) (α slack : ℝ) (hp : 0≤α) (hs : 0≤slack)
    (pass : ¬X.prefixDeviates (fun _ _=>Q) (clockThreshold (fun _ _=>Q) α slack) S 0 ⟨initial n,xs⟩ t) :
    let y := tapeData X S t xs
    (((Q ∩ xs.toFinset) \ (y.input S).suffix.toFinset).card:ℝ)≤2*α*Q.card+slack := by
  intro y
  by_cases hz : S=0
  · subst S
    change (((Q ∩ xs.toFinset) \ xs.toFinset).card:ℝ) ≤ _
    rw [Finset.sdiff_eq_empty_iff_subset.mpr Finset.inter_subset_right,Finset.card_empty,Nat.cast_zero]
    positivity
  · have info := X.prefix_each_stage (fun _ _=>Q) (clockThreshold (fun _ _=>Q) α slack) S 0 t y.cur y.pair y.third
      (fun _=>rfl) (by intro k _;simp only [Nat.zero_add];rfl) pass 0 (Nat.pos_of_ne_zero hz)
    change (((Q ∩ xs.toFinset) \ _).card) < ⌈2*((Q ∩ xs.toFinset).card:ℝ)*α+slack⌉₊ at info
    have less : ((Q∩xs.toFinset).card:ℝ) ≤ Q.card := by exact_mod_cast Finset.card_le_card (Finset.inter_subset_left : Q∩xs.toFinset⊆Q)
    have first := (Nat.lt_ceil.mp info).le
    change (((Q ∩ xs.toFinset) \ (y.cur S).unread.toFinset).card:ℝ) ≤ _
    simpa only [Nat.zero_add] using first.trans (by nlinarith only [mul_le_mul_of_nonneg_right less hp] : 2*((Q∩xs.toFinset).card:ℝ)*α+slack≤2*α*Q.card+slack)

/-- Any initial loss, including arrival in the reference censor window, is
charged separately from later destruction of the remaining comparison edges. -/
theorem split_early_loss (Q start suffix : Finset (Edge n)) (u v : ℝ)
    (early : ((Q \ start).card:ℝ)≤u) (later : (((Q∩start) \ suffix).card:ℝ)≤v) :
    ((Q \ suffix).card:ℝ)≤u+v := by
  have sub : Q \ suffix ⊆ (Q \ start) ∪ ((Q∩start) \ suffix) := by
    intro e he;obtain ⟨inside,out⟩:=mem_sdiff.mp he
    by_cases keep : e∈start
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨inside,keep⟩,out⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨inside,keep⟩)
  have count := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  exact (show ((Q \ suffix).card:ℝ) ≤ ((Q \ start).card:ℝ)+(((Q∩start) \ suffix).card:ℝ) by exact_mod_cast count).trans (add_le_add early later)

end MatchingPTAS.Acquisition
