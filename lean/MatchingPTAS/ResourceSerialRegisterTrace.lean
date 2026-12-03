import MatchingPTAS.ResourceSerialOperation
import MatchingPTAS.ResourceSerialClockTrace

/-! Transient arithmetic and retained rows on a single copy of the actual
stream, up to any given record. The realized quota plan may have been
generated for a longer horizon. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap w v t : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

def rowCounter {E : Type} (q : ℕ) : List E→ℕ→WithGates ℕ
  | [],z=>⟨z,0⟩
  | _::xs,z=>
    let inc:=plus (fromNat q z) (zero q) true
    let rest:=rowCounter q xs (val inc.result.1)
    ⟨rest.result,inc.gates+rest.gates⟩

theorem row_counter {E : Type} (q : ℕ) (xs : List E) (z : ℕ) (room : z+xs.length<2^q) :
    (rowCounter q xs z).result=z+xs.length ∧ (rowCounter q xs z).gates=xs.length*(5*q) := by
  induction xs generalizing z with
  | nil=>simp [rowCounter]
  | cons x xs ih=>
    have add:=quota_tally q z true (by simp only [bit,if_true];simp only [List.length_cons] at room;omega)
    change val _=z+1 ∧ _ at add
    have rest:=ih (z+1) (by simp only [List.length_cons] at room;omega)
    simp only [rowCounter,add.1,add.2,rest.1,rest.2,List.length_cons,Nat.succ_mul];omega

def RegisterMachine.cursorBill (m : RegisterMachine a n cap w v) :=
  replayBill n a.K cap v m.B+(a.K*cap)*(5*m.countWidth)

def RegisterMachine.cursor (m : RegisterMachine a n cap w v) (op : Operation n a.K)
    (old : Option (StoredFrame n a.K cap a.B w)) : WithGates ℕ :=
  let reading:=fun (s : StoredFrame n a.K cap a.B w) (g : Fin a.K) (killed : Option (Vertices n))=>
    let seen:=entryReplay m.ids m.B s.boxes g killed
    let count:=rowCounter m.countWidth seen.result 0
    WithGates.mk count.result (seen.gates+count.gates)
  match old,op with
  | none,_=>⟨0,0⟩
  | some _,.arrival ..=>⟨a.K,0⟩
  | some s,.boundary (.mark g)=>reading s g none
  | some s,.boundary (.reference g _)=>reading s g (some s.censors[g.val])
  | _,_=>⟨0,0⟩

theorem RegisterMachine.cursor_exact (m : RegisterMachine a n cap w v) (P : Record n→Prop)
    (old : Option (StoredFrame n a.K cap a.B w)) (link : ∀x,P x→ recordBound m.B x)
    (source : FrameInvariant P (frameGuard m.guardWidth) (m.dec old)) (op : Operation n a.K) :
    (m.cursor op old).result=batchesDue (a.code m.units) op (m.dec old) ∧
    (m.cursor op old).gates≤op.cost 0 m.cursorBill := by
  cases old with
  | none=>cases op <;> simp [cursor,batchesDue,dec,Op.cost]
  | some s=>
    have call (g : Fin a.K) (row : Option (Vertices n)) :=
      recipe_replay a m.ids m.B (val m.one) m.units s g row (fun j x hx=>link x ((source.2 j).1 x hx))
    have count (g : Fin a.K) (row : Option (Vertices n)):=row_counter m.countWidth (entryReplay m.ids m.B s.boxes g row).result 0
      (by simpa using (call g row).2.1.trans_lt m.short)
    have bill (g : Fin a.K) (row : Option (Vertices n)) :
        (entryReplay m.ids m.B s.boxes g row).gates+
        (rowCounter m.countWidth (entryReplay m.ids m.B s.boxes g row).result 0).gates≤m.cursorBill:=by
      rw [(count g row).2];exact Nat.add_le_add (call g row).2.2 (Nat.mul_le_mul_right _ (call g row).2.1)
    cases op with
    | arrival j x=>exact ⟨rfl,le_rfl⟩
    | boundary z=>
      cases z with
      | mark g=>exact ⟨(count g none).1.trans (by simp only [Nat.zero_add,(call g none).1];rfl),bill g none⟩
      | reference g i=>exact ⟨(count g (some s.censors[g.val])).1.trans (by simpa [batchesDue,dec,StoredFrame.denote] using congrArg List.length (call g (some s.censors[g.val])).1),bill g _⟩
      | candidates | degrees | close | freeze=>exact ⟨rfl,Nat.zero_le _⟩

def RegisterMachine.walk (m : RegisterMachine a n cap w v) (bits : WordTape t) :
    List (Operation n a.K)→Option (StoredFrame n a.K cap a.B w)→ℕ→WithGates (Option (StoredFrame n a.K cap a.B w)×ℕ)
  | [],old,off=>⟨(old,off),0⟩
  | op::ops,old,off=>
    let used:=m.cursor op old
    let current:=m.execute bits off op old
    let late:=m.walk bits ops current.result (off+used.result)
    ⟨late.result,used.gates+current.gates+late.gates⟩

theorem RegisterMachine.prefix_run (m : RegisterMachine a n cap w v) (P : Record n→Prop) (A H U : ℕ)
    (model : m.Model P A H) (ops : List (Operation n a.K))
    (old : Option (StoredFrame n a.K cap a.B w)) (valid : m.valid P A U old) (bits : WordTape t) (off : ℕ)
    (commands : ∀o∈ops,m.Command A o) (labels : ∀o∈ops,validOp P o)
    (room : U+((ops.map clockCost).sum+1)*A<2^w)
    (guards : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ U+(ops.map clockCost).sum*A<2^m.guardWidth ∧ m.S<2^m.guardWidth) :
    let code:=a.code (cap:=cap) m.units
    let job:=m.walk bits ops old off
    let order:=trail (opsTree code (frameGuard m.guardWidth) ops (m.dec old)) (repaired bits) off
    order=⟨some (m.dec job.result.1),job.result.2⟩ ∧ m.valid P A (U+(ops.map clockCost).sum*A) job.result.1 ∧
    job.gates≤(ops.map (Op.cost m.arrivalBill (m.boundaryBill H+m.cursorBill))).sum := by
  induction ops generalizing old off U with
  | nil=>simpa [walk,opsTree,trail] using valid
  | cons op ops ih=>
    intro code job order
    let run:=m.execute bits off op old
    let cur:=m.cursor op old
    have sp:=room;have total:=guards.2.2.1
    simp only [List.map_cons,List.sum_cons,Nat.add_mul] at sp total
    have first:=m.operation P A H U model old valid op (commands _ List.mem_cons_self) (labels _ List.mem_cons_self)
      (by omega) ⟨guards.1,guards.2.1,by omega,guards.2.2.2⟩ bits off
    have cursor:=m.cursor_exact P old model.link valid.1 op
    have later:=ih (U+clockCost op*A) run.result first.2.2 (off+cur.result)
      (fun x hx=>commands x (List.mem_cons_of_mem _ hx)) (fun x hx=>labels x (List.mem_cons_of_mem _ hx))
      (by rw [Nat.add_mul];omega) ⟨guards.1,guards.2.1,by omega,guards.2.2.2⟩
    have traced:=repair_path (frameAction code (frameGuard m.guardWidth) op (m.dec old)) bits off
    rw [←first.1,action_cursor,←cursor.1] at traced
    have connection : order=trail (opsTree code (frameGuard m.guardWidth) ops (m.dec run.result)) (repaired bits) (off+cur.result):=by
      dsimp only [order,opsTree];rw [trail_lift,trail_then,traced];rfl
    refine ⟨connection.trans later.1,?_,?_⟩
    · simpa only [job,walk,List.map_cons,List.sum_cons,Nat.add_mul,Nat.add_assoc] using later.2.1
    · have fee : cur.gates+run.gates≤op.cost m.arrivalBill (m.boundaryBill H+m.cursorBill):=by
        have ac:=first.2.1;have cc:=cursor.2;change run.gates≤_ at ac;change cur.gates≤_ at cc
        cases op <;> simp only [Op.cost] at * <;> omega
      exact Nat.add_le_add fee later.2.2

end MatchingPTAS.Resources.Serial
