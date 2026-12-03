import MatchingPTAS.ResourceSerialStage
import MatchingPTAS.ResourceSerialCommonGrid

namespace MatchingPTAS.Resources.Serial

def widenAcc {w} (o : ℕ) (s : Acc w) : Acc o :=
  ⟨resizeWord o s.positive,resizeWord o s.negative⟩

theorem widen_acc {w} (o : ℕ) (h : w≤o) (s : Acc w) :
    signed (widenAcc o s)=signed s ∧ used (widenAcc o s)=used s := by
  have weak : 2^w≤(2:ℕ)^o:=Nat.pow_le_pow_right (by decide) h
  simp [signed,used,widenAcc,resize_word _ s.positive ((val_lt _).trans_le weak),
    resize_word _ s.negative ((val_lt _).trans_le weak)]

theorem list_range_sum {A : Type} [AddCommMonoid A] (f : ℕ→A) (N : ℕ) :
    ((List.range N).map f).sum=∑j∈Finset.range N,f j:=by
  induction N with
  | zero=>simp
  | succ n ih=>simp [List.range_succ,Finset.sum_range_succ,ih]

/-- The degree counters have independent positive and negative registers.
An additional D+2 high bits suffice for their serial accumulation. -/
def stageWord {n w} (es : List (Edge n)) (D K C l : ℕ) (pol : ℕ→ℚ)
    (test : Finset (Edge n)→WithGates Bool) (rate : Word w) : WithGates (Bool×Word (w+D+2)) :=
  let jobs:=fun j=>jobScan (position es D K C l j pol test rate) (es.length^j) le_rfl (empty w) 0
  let widened:=(List.range (D+1)).map (fun j=>widenAcc (w+D+2) (jobs j).result)
  let added:=addStages widened (empty (w+D+2)) 0
  let out:=signWord added.result
  ⟨out.result,(∑j∈Finset.range (D+1),(jobs j).gates)+added.gates+out.gates⟩

theorem stage_word {n w} (es : List (Edge n)) (D K C l : ℕ) (pol : ℕ→ℚ)
    (test : Finset (Edge n)→WithGates Bool) (rate : Word w) :
    let abstract:=stageRows es D K C l pol test rate
    let concrete:=stageWord es D K C l pol test rate
    termValue concrete.result=abstract.1 ∧
      concrete.gates=abstract.2+(D+1)*(10*(w+D+2))+(16*(w+D+2)+1) := by
  let o:=w+D+2
  let jobs:=fun j=>jobScan (position es D K C l j pol test rate) (es.length^j) le_rfl (empty w) 0
  let rows:=(List.range (D+1)).map (fun j=>widenAcc o (jobs j).result)
  have wo : w≤o:=by dsimp[o];omega
  have len : rows.length=D+1:=by simp [rows]
  let H:=2*(2^w)
  have bound (x) (mem:x∈rows) : used x ≤ H := by
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp mem
    rw [(widen_acc o wo _).2];unfold used H
    have p:=val_lt (jobs j).result.positive
    have m:=val_lt (jobs j).result.negative
    omega
  have fits : used (empty o)+rows.length*H<2^o:=by
    have s : D+1<2^(D+1):=Nat.lt_two_pow_self
    have s':=(Nat.mul_lt_mul_of_pos_right s (Nat.pow_pos (by decide : 0<2) (n:=w+1)))
    simpa only [used,empty,val_zero,zero_add,len,H,o,show w+D+2=(D+1)+(w+1) by omega,
      pow_add,pow_one,Nat.mul_comm 2 (2^w)] using s'
  obtain ⟨v,c⟩:=add_stages rows (empty o) 0 H bound fits
  let sum:=addStages rows (empty o) 0
  obtain ⟨out,g⟩:=sign_word sum.result
  have z : (rows.map signed).sum=∑j∈Finset.range (D+1),signed (jobs j).result:=by
    simp only [rows,List.map_map,Function.comp_def,(widen_acc o wo _).1]
    apply list_range_sum
  exact ⟨out.trans (v.trans (by simp [signed,empty,z,stageRows,jobs])),
    by change _+sum.gates+(signWord sum.result).gates=_;rw [g,show sum.gates=_ from c,len,Nat.zero_add];rfl⟩

end MatchingPTAS.Resources.Serial
