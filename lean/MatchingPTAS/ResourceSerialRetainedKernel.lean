import MatchingPTAS.ResourceSerialPaidTransition

/-! Literal online registers are retained between independent conditional
updates. Projecting away their representation recovers the metered child
law while preserving its actual gate count. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall UnknownLength
variable {O I W n cap w v : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

def carryReceipt {X Y} {d} (tree : CoinPlan X d) (t : ℕ) (act : WordTape t→WithGates Y) (S P : ℕ) :
    PMF (MeteredChild Y) :=
  (actualTickets t tree 0).map (fun z=>let a:=act z;⟨a.result,S,a.gates+(fairSerial tree z 0 0).gates,P⟩)

def projectChild {Y X : Type} (f : Y→X) (r : MeteredChild Y) : MeteredChild X :=
  ⟨f r.value,r.stored,r.work,r.peak⟩

theorem carry_project {X Y} {d} (tree : CoinPlan X d) (t : ℕ) (act : WordTape t→WithGates Y) (S P : ℕ) (f : Y→X) :
    (carryReceipt tree t act S P).map (projectChild f)=transitionReceipt tree t
      (fun z=>let y:=act z;⟨f y.result,y.gates⟩) S P:=by
  unfold carryReceipt transitionReceipt;rw [PMF.map_comp];rfl

def RegisterMachine.carriedNext (m : RegisterMachine a n cap w v) (q t S peak : ℕ)
    (pc : ClockPC (Window a.K)) (old : Option (StoredFrame n a.K cap a.B w)) (x : Record n) :=
  carryReceipt (nextRegisterTree (a.code m.units) (frameGuard m.guardWidth) pc (m.dec old) x) t
    (m.nextRecord q pc old x) S peak

theorem RegisterMachine.carried_next (m : RegisterMachine a n cap w v) (P : Record n→Prop)
    (A H U q S peak t : ℕ) (model : m.Model P A H) (pc : ClockPC (Window a.K)) (positive : 0<q)
    (bounds : ValidPC (fun y=>y.2<2^q) pc) (old : Option (StoredFrame n a.K cap a.B w)) (valid : m.valid P A U old)
    (x : Record n) (physical : P x) (commands : ∀j∈(afterOne pc).1,m.Command A (.boundary j))
    (room : U+2*A<2^w) (guards : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ U+A<2^m.guardWidth ∧ m.S<2^m.guardWidth) :
    let law:=m.carriedNext q t S peak pc old x
    law.map (projectChild (fun s=>(s.1,m.dec s.2)))=m.nextCharge q t S peak pc old x ∧
    ∀r∈law.support,m.valid P A (U+A) r.value.2:=by
  intro law
  refine ⟨carry_project ..,?_⟩
  intro r hr
  obtain ⟨z,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hr
  exact (m.next_record P A H U q model pc positive bounds old valid x physical commands room guards z).2.1

def RegisterMachine.carriedStart (m : RegisterMachine a n cap w v) (q t N S peak : ℕ) (ss : List (Window a.K×Request)) :=
  let colors:=packedColorTree n a.seedTime (outerRowSlots a.seedTime)
  carryReceipt (initialRegisterTree (a.code (cap:=cap) m.units) (frameGuard m.guardWidth) colors ss N) t (m.initialize q N ss) S peak

theorem RegisterMachine.carried_start (m : RegisterMachine a n cap w v) (P : Record n→Prop)
    (A H q N S peak t : ℕ) (model : m.Model P A H) (positive : 0<q) (fit : N<2^q)
    (ss : List (Window a.K×Request)) (commands : ∀row∈ss,m.Command A (.boundary row.1))
    (room : A<2^w) (guards : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ m.S<2^m.guardWidth) :
    let law:=m.carriedStart q t N S peak ss
    law.map (projectChild (fun s=>(s.1,m.dec s.2)))=m.startCharge q t N S peak ss ∧
    ∀r∈law.support,m.valid P A 0 r.value.2:=by
  intro law
  refine ⟨carry_project ..,?_⟩
  intro r hr
  obtain ⟨z,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hr
  exact (m.initial_state P A H q N model positive fit ss commands room guards z).2.1

end MatchingPTAS.Resources.Serial
