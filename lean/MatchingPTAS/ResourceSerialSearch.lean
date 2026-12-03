import MatchingPTAS.ResourceSerialMatching
import MatchingPTAS.ResourceSerialValue

/-! # Boolean-gate costs along the installed finite subset search
Each visited mask runs an actual compatibility scan and reads both matching
weights from physical records. No class comparison is treated as an oracle.
The subset selection masks and edge lists are the input to this kernel. -/
namespace MatchingPTAS.Resources.Serial
open Improvement

def setValue {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u : ℕ) (S : Finset (Edge n)) :=
  weightsSum (bankValue ids bank unit) u (edgeArray S) (zero u) 0

def compareMatch {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u : ℕ) (best next : Finset (Edge n)) : WithGates Bool :=
  let good:=matchingCheck ids next
  let a:=setValue ids bank unit u best
  let b:=setValue ids bank unit u next
  let inc:=below a.result b.result
  let ok:=gAnd good.result inc.result
  ⟨ok.result,good.gates+a.gates+b.gates+inc.gates+ok.gates⟩

def maskGates (k cap u v L : ℕ) := L^2*(12*v+6)+2*L*(k*cap*(6*v)+5*u)+6*u+2

theorem compare_match {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u L W : ℕ) (best next : Finset (Edge n)) (ss : best.card≤L) (tt : next.card≤L)
    (wb : ∀e∈best,retainedWeight bank unit e≤W) (wn : ∀e∈next,retainedWeight bank unit e≤W)
    (room : L*W<2^u) :
    (compareMatch ids bank unit u best next).result=
      (cleanArray next && decide (value (retainedWeight bank unit) best<value (retainedWeight bank unit) next)) ∧
    (compareMatch ids bank unit u best next).gates≤maskGates k cap u v L := by
  obtain ⟨a,ca⟩:=retained_value (u:=u) ids bank unit best W wb ((Nat.mul_le_mul_right W ss).trans_lt room)
  obtain ⟨b,cb⟩:=retained_value (u:=u) ids bank unit next W wn ((Nat.mul_le_mul_right W tt).trans_lt room)
  obtain ⟨clean,cc⟩:=matching_check ids next
  obtain ⟨cp,cs⟩:=below_spec (setValue ids bank unit u best).result (setValue ids bank unit u next).result
  change val (setValue ids bank unit u best).result=_ at a
  change val (setValue ids bank unit u next).result=_ at b
  change (setValue ids bank unit u best).gates≤_ at ca
  change (setValue ids bank unit u next).gates≤_ at cb
  rw [a,b] at cp
  refine ⟨by simp only [compareMatch,gAnd,clean,cp],?_⟩
  simp only [compareMatch,gAnd,cs,maskGates]
  have r1:=cc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left tt 2))
  have r2:=ca.trans (Nat.mul_le_mul_right _ ss)
  have r3:=cb.trans (Nat.mul_le_mul_right _ tt)
  nlinarith only [r1,r2,r3]

def explore {n k cap v m} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u : ℕ) (label : Fin m→Edge n) (j : ℕ) (hj : j≤2^m) (best : Finset (Edge n)) (spent : ℕ) :
    WithGates (Finset (Edge n)) :=
  match j with
  | 0=>⟨best,spent⟩
  | j+1=>
    let candidate:=maskSet label ⟨j,hj⟩
    let better:=compareMatch ids bank unit u best candidate
    explore ids bank unit u label j (by omega) (if better.result then candidate else best) (spent+better.gates)

private theorem mask_small {n m : ℕ} (f : Fin m→Edge n) (z : Fin (2^m)) : (maskSet f z).card≤m := by
  unfold maskSet;exact Finset.card_image_le.trans ((Finset.card_filter_le ..).trans_eq (by simp))

theorem explore_masks {n k cap v m} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u W : ℕ) (labels : Fin m→Edge n) (j : ℕ) (hj : j≤2^m) (best : Finset (Edge n)) (spent : ℕ)
    (small : best.card≤m) (weights : ∀e,retainedWeight bank unit e≤W) (fit : m*W<2^u) :
    (explore ids bank unit u labels j hj best spent).result=maskSearch labels (retainedWeight bank unit) j hj best ∧
    (explore ids bank unit u labels j hj best spent).gates≤spent+j*maskGates k cap u v m := by
  induction j generalizing best spent with
  | zero=>simp [explore,maskSearch]
  | succ j ih=>
    let now:=maskSet labels ⟨j,hj⟩
    let c:=compareMatch ids bank unit u best now
    have sz:=mask_small labels ⟨j,hj⟩
    have ⟨semantic,bc⟩:=compare_match ids bank unit u m W best now small sz (fun e _=>weights e) (fun e _=>weights e) fit
    change c.result=_ at semantic;change c.gates≤_ at bc
    let next:=if c.result then now else best
    have valNext : next.card≤m:=by dsimp [next];split <;> assumption
    obtain ⟨val,cost⟩:=ih (by omega) next (spent+c.gates) valNext
    constructor
    · change (explore ids bank unit u labels j _ next _).result=_
      rw [val,maskSearch];simp only [next,semantic,now]
    · change (explore ids bank unit u labels j _ next _).gates≤_
      apply cost.trans;rw [Nat.add_mul,one_mul];omega

theorem local_search {n k cap v} (ids : n≤2^v) (bank : Bank n k cap) (unit : Record n→ℕ)
    (u W : ℕ) (S : Finset (Edge n)) (weights : ∀e,retainedWeight bank unit e≤W) (fit : S.card*W<2^u) :
    let xs:=edgeArray S
    let job:=explore ids bank unit u xs.get (2^xs.length) le_rfl ∅ 0
    job.result=fastOpt S (retainedWeight bank unit) ∧ job.gates≤2^S.card*maskGates k cap u v S.card := by
  obtain ⟨v,c⟩:=explore_masks ids bank unit u W (edgeArray S).get (2^(edgeArray S).length) le_rfl ∅ 0
    (by simp) weights (by simpa using fit)
  refine ⟨v,?_⟩;simpa using c

end MatchingPTAS.Resources.Serial
