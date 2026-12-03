import MatchingPTAS.ResourceFairStateKernels
import MatchingPTAS.ResourceSerialHorizonPrefix
import MatchingPTAS.ResourceFairTicketLaw

/-! The input state contains the exact clock of this copy, even when it
stops early. The next record and its following boundary updates use the
same fresh tickets as the streaming kernel. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap w v t : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

private theorem boundary_meter (js : List (Window k)) (arrival boundary : ℕ) :
    ((entryOps (X:=Record n) js).map (Op.cost arrival boundary)).sum=js.length*boundary ∧
    ((entryOps (X:=Record n) js).map clockCost).sum=0:=by
  induction js with
  | nil=>simp [entryOps]
  | cons j js ih=>
    simp only [entryOps,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    rw [ih.1,ih.2];simp [Op.cost,clockCost];ring

def RegisterMachine.nextRecord (m : RegisterMachine a n cap w v) (q : ℕ)
    (pc : ClockPC (Window a.K)) (old : Option (StoredFrame n a.K cap a.B w))
    (x : Record n) (bits : WordTape t) :=
  let tick:=oneClock q pc
  let ops:=.arrival (pc.current.map Prod.fst) x :: entryOps tick.result.1
  let job:=m.walk bits ops old 0
  WithGates.mk (tick.result.2,job.result.1) (tick.gates+job.gates)

theorem RegisterMachine.next_record (m : RegisterMachine a n cap w v) (P : Record n→Prop)
    (A H U q : ℕ) (model : m.Model P A H) (pc : ClockPC (Window a.K)) (positive : 0<q)
    (bounds : ValidPC (fun y=>y.2<2^q) pc) (old : Option (StoredFrame n a.K cap a.B w)) (valid : m.valid P A U old)
    (x : Record n) (physical : P x) (commands : ∀j∈(afterOne pc).1,m.Command A (.boundary j))
    (room : U+2*A<2^w) (guards : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ U+A<2^m.guardWidth ∧ m.S<2^m.guardWidth)
    (bits : WordTape t) :
    let code:=a.code (cap:=cap) m.units
    let tree:=nextRegisterTree code (frameGuard m.guardWidth) pc (m.dec old) x
    let s:=m.nextRecord q pc old x bits
    (s.result.1,m.dec s.result.2)=fairPath tree bits 0 ∧ m.valid P A (U+A) s.result.2 ∧
      s.gates≤(1+(afterOne pc).1.length)*(6*q)+m.arrivalBill+(afterOne pc).1.length*(m.boundaryBill H+m.cursorBill):=by
  intro code tree s
  let ops:=oneRecordOps pc x
  have count : (ops.map clockCost).sum=1:=by
    simp only [ops,oneRecordOps,List.map_cons,List.sum_cons,clockCost,(boundary_meter (n:=n) (afterOne pc).1 0 0).2,Nat.add_zero]
  have fee : (ops.map (Op.cost m.arrivalBill (m.boundaryBill H+m.cursorBill))).sum=
      m.arrivalBill+(afterOne pc).1.length*(m.boundaryBill H+m.cursorBill):=by
    exact congrArg (m.arrivalBill+·) (boundary_meter (n:=n) (afterOne pc).1 m.arrivalBill (m.boundaryBill H+m.cursorBill)).1
  have run:=m.prefix_run P A H U model ops old valid bits 0 (by
    intro o ho;rcases List.mem_cons.mp ho with rfl|h
    · trivial
    · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp h;exact commands _ hj)
    (by intro o ho;rcases List.mem_cons.mp ho with rfl|h
        · intro j y eq;cases eq;exact physical
        · obtain ⟨j,_,rfl⟩:=List.mem_map.mp h;intro j y eq;cases eq)
    (by simpa only [count] using room) (by simpa only [count,one_mul] using guards)
  have clk:=one_clock q positive pc bounds.2 bounds.1
  simp only [s,nextRecord,clk.1]
  have path:=run.1
  rw [repair_path] at path
  have value:=Option.some.inj (congrArg Trail.out path)
  have validNext : m.valid P A (U+A) (m.walk bits ops old 0).result.1:=by simpa only [count,one_mul] using run.2.1
  refine ⟨?_,by simpa only [ops,oneRecordOps] using validNext,?_⟩
  · rw [show fairPath tree bits 0=_ from fair_path_map ..];exact congrArg (fun y=>((afterOne pc).2,y)) value.symm
  · exact (Nat.add_le_add clk.2 (run.2.2.trans_eq fee)).trans_eq (Nat.add_assoc ..).symm

end MatchingPTAS.Resources.Serial
