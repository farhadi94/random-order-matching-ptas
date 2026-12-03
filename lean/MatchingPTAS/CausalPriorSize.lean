import MatchingPTAS.CausalArchiveGrowth
import MatchingPTAS.CausalProspectiveRows

/-! Only bounds on the completed price slots are needed at a given
chronological cutoff. Later slots can have arbitrary contents. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources OuterCut
variable {k n cap : ℕ}

def priorBoxes (b : Vector (Box (Record n) cap) k) (q : ℕ) :=
  Vector.ofFn (fun j : Fin k=>if j.val<q then b[j.val] else .live [] (by simp))

theorem prior_edges (b : Vector (Box (Record n) cap) k) (q : ℕ) (j : Fin k) :
    slotEdges (priorBoxes b q) j=if j.val<q then slotEdges b j else ∅ := by
  by_cases seen : j.val<q <;> simp [slotEdges,priorBoxes,seen,UnknownLength.edgeSet,Box.rows]

theorem prior_graph (b : Vector (Box (Record n) cap) k) (q : ℕ) :
    prefixGraph (priorBoxes b q) q=prefixGraph b q := by
  apply prefix_ext
  intro j earlier
  simp [priorBoxes,earlier]

theorem TuningInput.archive_so_far {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n r cap : ℕ)
    (b : Vector (Box (Record n) cap) ((outerRounds t.gain)*(I+1)*(priceSlots W τ)))
    (o : Fin (outerRounds t.gain)) (s : Fin (I+1)) :
    let q:=epoch o s*priceSlots W τ
    (∀u p,(slotID u (0:Fin (I+1)) p).val<q → (slotEdges b (slotID u 0 p)).card=0) →
    (∀u (i : Fin I) p,(slotID u i.succ p).val<q → (slotEdges b (slotID u i.succ p)).card≤(t.innerAt I u i).archive*r) →
    (prefixGraph b q).card≤t.innerFactor I o (s.val-1)*r := by
  intro q empty size
  let B:=priorBoxes b q
  have out (u : Fin (outerRounds t.gain)) (p : Fin (priceSlots W τ)) : (slotEdges B (slotID u (0:Fin (I+1)) p)).card=0 := by
    rw [prior_edges];split
    next old=>exact empty u p old
    next=>rfl
  have inc (u : Fin (outerRounds t.gain)) (j : Fin I) (p : Fin (priceSlots W τ)) :
      (slotEdges B (slotID u j.succ p)).card≤(t.innerAt I u j).archive*r := by
    rw [prior_edges];split
    next old=>exact size u j p old
    next=>exact Nat.zero_le _
  have all:=t.archive_growth I n r cap B out inc o
  have zero : t.innerFactor I o 0=t.outerFactor I o:=rfl
  have bound (v : Fin (I+1)) : (prefixGraph B (epoch o v*priceSlots W τ)).card≤t.innerFactor I o (v.val-1)*r := by
    cases v using Fin.cases with
    | zero=>simpa only [epoch,Fin.val_zero,Nat.add_zero,Nat.zero_sub,zero] using all.1
    | succ i=>simpa only [epoch,Fin.val_succ,Nat.add_sub_cancel,Nat.add_assoc] using all.2 i
  rw [←prior_graph b q]
  exact bound s

end MatchingPTAS.CausalCall
