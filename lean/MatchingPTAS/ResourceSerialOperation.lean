import MatchingPTAS.ResourceSerialGuardedWrite
import MatchingPTAS.ResourceFairOperationCursor
import MatchingPTAS.ResourceSerialPaidSource

/-! A single evaluator for every instruction in the installed copy. When a
record or a quota boundary is processed, all archived records and signed
register values used in the next instruction are returned explicitly. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap w v : ℕ} {τ : ℚ}

structure RegisterMachine (a : ProgramRecipe O I W τ) (n cap w v : ℕ) where
  ids : n≤2^v
  B : ℕ
  C : ℕ
  S : ℕ
  rateWidth : ℕ
  countWidth : ℕ
  clockWidth : ℕ
  short : a.K*cap<2^countWidth
  capFits : cap<2^countWidth
  one : Word w
  units : Record n→ℕ
  guardWidth : ℕ
  score : StoredFrame n a.K cap a.B w→Fin a.K→ℕ→List (Record n)→Fin n→WithGates (Bool×Word w)
  limit : Fin a.K→ℕ→Word w

variable {a : ProgramRecipe O I W τ}

def RegisterMachine.arrivalBill (m : RegisterMachine a n cap w v) :=
  voteWork n a.K v m.B m.C (wordBits (m.S+1)) (m.rateWidth+1)+commitCost n a.K v m.B m.C w m.countWidth+22*a.K

def RegisterMachine.boundaryBill (m : RegisterMachine a n cap w v) (H : ℕ) :=
  boundaryWork n a.K cap v m.B m.clockWidth m.countWidth w H+22*a.K

def RegisterMachine.raw {t} (m : RegisterMachine a n cap w v) (bits : WordTape t) (off : ℕ)
    (op : Operation n a.K) (s : StoredFrame n a.K cap a.B w) :=
  match op with
  | .arrival win x=>serialArrival a m.ids m.B m.C (wordBits (m.S+1)) (m.rateWidth+1) m.countWidth m.capFits
      m.one m.units win s x bits off
  | .boundary cmd=>storedBoundary a m.ids m.B m.clockWidth m.countWidth m.short m.capFits m.one m.units cmd s
      (m.score s) m.limit bits off

def RegisterMachine.execute {t} (m : RegisterMachine a n cap w v) (bits : WordTape t) (off : ℕ)
    (op : Operation n a.K) : Option (StoredFrame n a.K cap a.B w)→WithGates (Option (StoredFrame n a.K cap a.B w))
  | none=>⟨none,0⟩
  | some s=>acceptStored (val m.one) (m.raw bits off op s)

def RegisterMachine.dec (m : RegisterMachine a n cap w v) : Option (StoredFrame n a.K cap a.B w)→Option (Frame n a.K cap a.B) :=
  Option.map (StoredFrame.denote (val m.one))

def RegisterMachine.valid (m : RegisterMachine a n cap w v) (P : Record n→Prop) (A U : ℕ)
    (s : Option (StoredFrame n a.K cap a.B w)) :=
  FrameInvariant P (frameGuard m.guardWidth) (m.dec s) ∧ optionGrid (val m.one) A U m.S (m.dec s)

structure RegisterMachine.Model (m : RegisterMachine a n cap w v) (P : Record n→Prop) (A H : ℕ) : Prop where
  positive : 0<val m.one
  unitBound : val m.one≤A
  stamp : m.S<2^m.clockWidth
  link : ∀x,P x→ recordBound m.B x
  thresholds : ∀j,(a.toll j).num.natAbs<2^m.C ∧ (a.toll j).den<2^m.C
  rates : Bounds (a.code (cap:=cap) m.units) m.rateWidth
  cuts : ∀j i,((val (m.limit j i)):ℤ)=⌊(val m.one:ℚ)*(a.code (cap:=cap) m.units).degreeLimit j i⌋
  scores : ∀s : StoredFrame n a.K cap a.B w,AllRows P (s.denote (val m.one))→
    ∀g i,Permitted (a.code (cap:=cap) m.units) (val m.one) A m.S (.candidates g i)→∀j : Fin a.K,
    (a.code (cap:=cap) m.units).group j=g→∀prior xs h,s.slots[j.val]=.reference prior (.live xs h)→∀root : Fin n,
    loadValue (val m.one) (m.score s j i xs root).result=
      (a.code m.units).score (s.denote (val m.one)).colors (s.denote (val m.one)).censors s.boxes j i xs root ∧
      (m.score s j i xs root).gates≤H

def RegisterMachine.Command (m : RegisterMachine a n cap w v) (A : ℕ) : Operation n a.K→Prop
  | .arrival ..=>True
  | .boundary z=>Permitted (a.code (cap:=cap) m.units) (val m.one) A m.S z ∧ stageId z+1<2^m.clockWidth

theorem RegisterMachine.operation {t} (m : RegisterMachine a n cap w v) (P : Record n→Prop) (A H U : ℕ)
    (model : m.Model P A H) (old : Option (StoredFrame n a.K cap a.B w)) (valid : m.valid P A U old)
    (op : Operation n a.K) (spec : m.Command A op) (label : validOp P op)
    (space : U+A<2^w)
    (guard : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ U+clockCost op*A<2^m.guardWidth ∧ m.S<2^m.guardWidth)
    (bits : WordTape t) (off : ℕ) :
    let code:=a.code (cap:=cap) m.units
    let result:=m.execute bits off op old
    m.dec result.result=fairPath (frameAction code (frameGuard m.guardWidth) op (m.dec old)) bits off ∧
    result.gates≤op.cost m.arrivalBill (m.boundaryBill H) ∧ m.valid P A (U+clockCost op*A) result.result := by
  intro code result
  have safe : safeOp code (val m.one) A m.S op:=by cases op with
    | arrival=>trivial
    | boundary=>exact spec.1
  cases old with
  | none=>
    have eq : m.dec result.result=none:=rfl
    refine ⟨by cases op <;> rfl,by exact Nat.zero_le _,?_⟩
    exact ⟨trivial,trivial⟩
  | some s=>
    let old:=s.denote (val m.one)
    have provenance : AllRows P old:=valid.1.2
    have grid : GridFrame (val m.one) A U m.S old:=valid.2
    have stored (j : Fin a.K) (x) (hx:x∈s.boxes[j.val].rows) : recordBound m.B x:=model.link x ((provenance j).1 x hx)
    let step:=m.raw bits off op s
    have raw : step.result.denote (val m.one)=fairPath (rawPlan code op old) bits off ∧
        step.gates+22*a.K≤op.cost m.arrivalBill (m.boundaryBill H):=by
      cases op with
      | arrival win x=>
        have job:=arrived_on_grid a m.ids m.B m.C m.S m.rateWidth m.countWidth m.capFits m.one model.positive m.units
          win s x bits off (model.link x (label win x rfl)) A U model.unitBound space grid model.rates model.thresholds
        exact ⟨job.1.trans (by simp [rawPlan,path_lift,fair_path_map,old,code]),Nat.add_le_add_right job.2 _⟩
      | boundary cmd=>
        have ok (j : Fin a.K) : stampOk s.slots[j.val] m.clockWidth :=by
          have gs : GridSlot (val m.one) A U m.S (s.slots[j.val].denote (val m.one)):=by
            simpa only [old,StoredFrame.denote,Vector.getElem_map] using (grid j).1
          cases e:s.slots[j.val] with
          | reference | frozen=>rw [e] at gs;exact fun x=>(gs.2 x).trans_lt model.stamp
          | candidates | degrees=>rw [e] at gs;exact fun x=>(gs.1.2 x).trans_lt model.stamp
          | stopped=>trivial
        have score (g i) (z:cmd=.candidates g i):=model.scores s provenance g i (z ▸ spec.1)
        have job:=full_boundary a m.ids m.B m.clockWidth m.countWidth H m.short m.capFits m.one model.positive m.units cmd s
          stored (m.score s) m.limit bits off spec.2 ok (fun g i eq j hj x xs pf hit r=>(score g i eq j hj x xs pf hit r).1)
          (fun g i eq j hj x xs pf hit r=>(score g i eq j hj x xs pf hit r).2) model.cuts
        exact ⟨job.1.trans (by simp [rawPlan,path_lift,old,code]),Nat.add_le_add_right job.2 _⟩
    obtain ⟨same,bill⟩:=actual_guarded_write code op s bits off step (val m.one) A U m.S m.guardWidth model.positive
      model.unitBound grid safe guard raw.1
    have real:=repair_path (frameAction code (frameGuard m.guardWidth) op (some old)) bits off
    have occur : (trail (frameAction code (frameGuard m.guardWidth) op (some old)) (repaired bits) off).out=some (m.dec result.result):=
      (congrArg Trail.out real).trans (congrArg some same.symm)
    have source:=step_source code (frameGuard m.guardWidth) P op (some old) _ (repaired bits) off valid.1 label occur
    have law:=raw_fair_supported code op old bits off
    have after:=grid_step code op old grid safe model.positive model.unitBound _ law
    rw [←raw.1] at after
    have good : optionGrid (val m.one) A (U+clockCost op*A) m.S (m.dec result.result):=by
      change optionGrid _ _ _ _ ((if (guardScan _).result then some step.result else none).map _)
      split <;> first | exact after | trivial
    exact ⟨same,bill.trans raw.2,source,good⟩

end MatchingPTAS.Resources.Serial
