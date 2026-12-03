import MatchingPTAS.ResourceSerialInitialState
import MatchingPTAS.ResourceSerialNextState
import MatchingPTAS.ResourceFamilyLedger
import MatchingPTAS.ResourceTreeWidth

/-! A conditional child receipt. It carries the actual serial gate count
for the register transaction and all bounded-retry ticket comparisons. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall UnknownLength
variable {O I W n cap w v : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

def transitionReceipt {X} {depth} (tree : CoinPlan X depth) (t : ℕ) (action : WordTape t→WithGates X)
    (resident scratch : ℕ) : PMF (MeteredChild X) :=
  (actualTickets t tree 0).map (fun z=>let paid:=action z
      ⟨paid.result,resident,paid.gates+(fairSerial tree z 0 0).gates,scratch⟩)

theorem receipt_transition {X} {depth} (tree : CoinPlan X depth) (t b S P work : ℕ)
    (action : WordTape t→WithGates X) (width : tree.widthBound b)
    (ok : ∀bits,(action bits).result=fairPath tree bits 0 ∧ (action bits).gates≤work) :
    let law:=transitionReceipt tree t action S P
    law.map MeteredChild.value=tree.fairLaw t ∧
    ∀r∈law.support,r.stored=S ∧ r.work≤work+depth*((t+1)*(2*(6*(b+1)+1))) ∧ r.peak=P :=by
  intro law
  constructor
  · rw [←actual_ticket_law t tree 0]
    dsimp only [law,transitionReceipt];rw [PMF.map_comp]
    apply congrArg (fun f=>PMF.map f (actualTickets t tree 0));funext z;exact (ok z).1
  · intro r h
    obtain ⟨z,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp h
    exact ⟨rfl,Nat.add_le_add (ok z).2 (by simpa only [Nat.zero_add] using (fair_serial tree z 0 0 b width).2),rfl⟩

def RegisterMachine.nextCharge (m : RegisterMachine a n cap w v) (q t S P : ℕ)
    (pc : ClockPC (Window a.K)) (old : Option (StoredFrame n a.K cap a.B w)) (x : Record n) :=
  let tree:=nextRegisterTree (a.code m.units) (frameGuard m.guardWidth) pc (m.dec old) x
  transitionReceipt tree t (fun z=>let s:=m.nextRecord q pc old x z
    ⟨(s.result.1,m.dec s.result.2),s.gates⟩) S P

theorem RegisterMachine.next_charge (m : RegisterMachine a n cap w v) (P : Record n→Prop)
    (A H U q S peak N t : ℕ) (model : m.Model P A H) (pc : ClockPC (Window a.K)) (positive : 0<q)
    (bounds : ValidPC (fun y=>y.2<2^q) pc) (old : Option (StoredFrame n a.K cap a.B w)) (valid : m.valid P A U old)
    (x : Record n) (physical : P x) (commands : ∀j∈(afterOne pc).1,m.Command A (.boundary j))
    (room : U+2*A<2^w) (guards : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ U+A<2^m.guardWidth ∧ m.S<2^m.guardWidth)
    (ss : List (Window a.K×Request)) :
    let law:=m.nextCharge q t S peak pc old x
    let colors:=packedColorTree n a.seedTime (outerRowSlots a.seedTime)
    let M:=fairCopy (a.code (cap:=cap) m.units) (frameGuard m.guardWidth) colors ss N t
    let d:=(afterOne pc).1.length
    law.map MeteredChild.value=M.step (pc,m.dec old) x ∧
    ∀r∈law.support,r.stored=S ∧ r.work≤(1+d)*(6*q)+m.arrivalBill+d*(m.boundaryBill H+m.cursorBill)+
       (1+d)*(a.K*cap+a.K)*((t+1)*(2*(6*(m.rateWidth+1)+1))) ∧ r.peak=peak :=by
  intro law colors M d
  let tree:=nextRegisterTree (a.code m.units) (frameGuard m.guardWidth) pc (m.dec old) x
  have width : tree.widthBound m.rateWidth:=CoinPlan.width_map _ _ (ops_width _ _ model.rates _ _)
  let action (z : WordTape t) : WithGates (ClockPC (Window a.K)×Option (Frame n a.K cap a.B)):=
    let s:=m.nextRecord q pc old x z
    ⟨(s.result.1,m.dec s.result.2),s.gates⟩
  have receipt:=receipt_transition tree t m.rateWidth S peak ((1+d)*(6*q)+m.arrivalBill+d*(m.boundaryBill H+m.cursorBill)) action width
    (fun z=>let paid:=m.next_record P A H U q model pc positive bounds old valid x physical commands room guards z
            ⟨paid.1,paid.2.2⟩)
  exact ⟨receipt.1.trans (next_register_law _ _ colors ss N t ..),by
    intro r hr;have rr:=receipt.2 r hr
    refine ⟨rr.1,?_,rr.2.2⟩
    have length : (oneRecordOps pc x).length=1+d:=by simp [oneRecordOps,entryOps,d,Nat.add_comm]
    simpa only [length] using rr.2.1⟩

def RegisterMachine.startCharge (m : RegisterMachine a n cap w v) (q t N S P : ℕ) (ss : List (Window a.K×Request)) :=
  let colors:=packedColorTree n a.seedTime (outerRowSlots a.seedTime)
  let tree:=initialRegisterTree (a.code (cap:=cap) m.units) (frameGuard m.guardWidth) colors ss N
  transitionReceipt tree t (fun z=>let s:=m.initialize q N ss z
    ⟨(s.result.1,m.dec s.result.2),s.gates⟩) S P

theorem RegisterMachine.start_charge (m : RegisterMachine a n cap w v) (P : Record n→Prop)
    (A H q N S peak t b : ℕ) (model : m.Model P A H) (positive : 0<q) (fit : N<2^q)
    (ss : List (Window a.K×Request)) (commands : ∀row∈ss,m.Command A (.boundary row.1))
    (room : A<2^w) (guards : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ m.S<2^m.guardWidth)
    (rates : Bounds (a.code (cap:=cap) m.units) b) (quota : requestsFit ss b)
    (pub : (packedColorTree n a.seedTime (outerRowSlots a.seedTime)).widthBound b) :
    let law:=m.startCharge q t N S peak ss
    let colors:=packedColorTree n a.seedTime (outerRowSlots a.seedTime)
    let M:=fairCopy (a.code (cap:=cap) m.units) (frameGuard m.guardWidth) colors ss N t
    law.map MeteredChild.value=M.start ∧
    ∀r∈law.support,r.stored=S ∧ r.work≤ss.length*(N*(5*q)+6*q)+ss.length*(6*q)+22*a.K+
      ss.length*(m.boundaryBill H+m.cursorBill)+(ss.length*(a.K*cap+a.K)+a.B*n+ss.length*N)*((t+1)*(2*(6*(b+1)+1))) ∧
      r.peak=peak :=by
  intro law colors M
  let tree:=initialRegisterTree (a.code (cap:=cap) m.units) (frameGuard m.guardWidth) colors ss N
  have width : tree.widthBound b:=by
    apply CoinPlan.width_then _ _ (plan_width _ _ _ _ quota);intro plan
    apply CoinPlan.width_then _ _ pub;intro z
    split
    · rw [CoinPlan.width_lift_iff];exact CoinPlan.width_map _ _ (ops_width _ _ rates _ _)
    · trivial
  let action (z : WordTape t) : WithGates (ClockPC (Window a.K)×Option (Frame n a.K cap a.B)):=
    let s:=m.initialize q N ss z
    ⟨(s.result.1,m.dec s.result.2),s.gates⟩
  have receipt:=receipt_transition tree t b S peak (ss.length*(N*(5*q)+6*q)+ss.length*(6*q)+22*a.K+ss.length*(m.boundaryBill H+m.cursorBill)) action width
    (fun z=>let paid:=m.initial_state P A H q N model positive fit ss commands room guards z
            ⟨paid.1,paid.2.2⟩)
  exact ⟨receipt.1.trans (initial_register_law ..),receipt.2⟩

end MatchingPTAS.Resources.Serial
