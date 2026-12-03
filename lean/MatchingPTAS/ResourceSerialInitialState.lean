import MatchingPTAS.ResourceSerialPrefixPayload
import MatchingPTAS.ResourceFairStateKernels
import MatchingPTAS.ResourceFairTicketLaw

/-! State retained by the startup kernel. All quota counters and zero-quota
boundary entries are materialized before the first physical record. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap w v t : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

def RegisterMachine.initialize (m : RegisterMachine a n cap w v) (q N : ℕ)
    (ss : List (Window a.K×Request)) (bits : WordTape t) :=
  let draw:=registerPlan q bits ss N 0
  let tick:=normalizeClock q draw.result.1
  let index:=outerRowSlots a.seedTime
  let colors:=packedColorTree n a.seedTime index
  let sample:=fairPath (lotteryTree n ((List.finRange O).map a.seedTime)) bits draw.result.2
  let init:=m.boot (storedOuter a.seedTime index sample)
  let job:=m.walk bits (entryOps tick.result.1) init.result (fairNext colors bits draw.result.2)
  WithGates.mk (tick.result.2,job.result.1) (draw.gates+tick.gates+init.gates+job.gates)

private theorem row_le_total (xs : List ℕ) {u : ℕ} (mem : u∈xs) : u≤xs.sum:=by
  induction xs with
  | nil=>simp at mem
  | cons y ys ih=>
    rcases List.mem_cons.mp mem with rfl|h
    · simp
    · exact (ih h).trans (Nat.le_add_left ..)

theorem RegisterMachine.initial_state (m : RegisterMachine a n cap w v) (P : Record n→Prop)
    (A H q N : ℕ) (model : m.Model P A H) (positive : 0<q) (fit : N<2^q)
    (ss : List (Window a.K×Request)) (commands : ∀row∈ss,m.Command A (.boundary row.1))
    (room : A<2^w) (guards : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ m.S<2^m.guardWidth)
    (bits : WordTape t) :
    let code:=a.code (cap:=cap) m.units
    let colors:=packedColorTree n a.seedTime (outerRowSlots a.seedTime)
    let tree:=initialRegisterTree code (frameGuard m.guardWidth) colors ss N
    let output:=m.initialize q N ss bits
    (output.result.1,m.dec output.result.2)=fairPath tree bits 0 ∧ m.valid P A 0 output.result.2 ∧
      output.gates≤ss.length*(N*(5*q)+6*q)+ss.length*(6*q)+22*a.K+ss.length*(m.boundaryBill H+m.cursorBill):=by
  intro code colors tree output
  let icoins:=planTree N ss N le_rfl
  let plan:=fairPath icoins bits 0
  let off:=fairNext icoins bits 0
  let f:=emptyFrame (k:=a.K) (cap:=cap) (fairPath colors bits off)
  let init:=m.boot (storedOuter a.seedTime (outerRowSlots a.seedTime) (fairPath (lotteryTree n ((List.finRange O).map a.seedTime)) bits off))
  let job:=m.walk bits (entryOps (advance plan).1) init.result (fairNext colors bits off)
  let frames:=opsTree code (frameGuard m.guardWidth) (entryOps (advance plan).1) (if frameGuard m.guardWidth f then some f else none)
  have prior:=trail_supported icoins (repaired bits) 0 plan (congrArg Trail.out (repair_path icoins bits 0))
  rw [show icoins.law=drawPlan N ss from planTree_law N ss N le_rfl] at prior
  obtain ⟨names,total⟩:=drawnPlan_spec ss N plan prior
  have len : plan.length=ss.length:=by simpa using congrArg List.length names
  have quota:=installed_quotas N q fit bits ss N 0 le_rfl
  change (registerPlan q bits ss N 0).result=(plan,off) ∧ _ at quota
  have tick:=normalize_clock q positive plan (fun z hz=>(row_le_total _ (List.mem_map_of_mem (f:=Prod.snd) hz)).trans_lt (total.trans_lt fit))
  have clocks:=(advance_budget plan)
  have clockbill : (normalizeClock q plan).gates≤ss.length*(6*q):=by
    rw [tick.2];apply Nat.mul_le_mul_right;omega
  have raw:=m.actual_prefix P A H model N ss [] (by simp) bits commands
    (by simpa using room) ⟨guards.1,guards.2.1,by simpa using
      (show 0<2^m.guardWidth from Nat.two_pow_pos _),guards.2.2⟩
  have nilOps : prefixOps plan ([] : List (Record n))=entryOps (advance plan).1:=by simp [prefixOps,oneTrace]
  have result : trail (opsTree code (frameGuard m.guardWidth) (prefixOps plan []) (if frameGuard m.guardWidth f then some f else none)) (repaired bits) (fairNext colors bits off)=
      ⟨some (m.dec (m.walk bits (prefixOps plan []) init.result (fairNext colors bits off)).result.1),(m.walk bits (prefixOps plan []) init.result (fairNext colors bits off)).result.2⟩:=raw.1
  rw [nilOps] at result
  have frames' : trail frames (repaired bits) (fairNext colors bits off)=⟨some (m.dec job.result.1),job.result.2⟩:=by
    exact result
  rw [repair_path] at frames'
  have joint : fairPath tree bits 0=((advance plan).2,fairPath frames bits (fairNext colors bits off)):=by
    dsimp only [tree,initialRegisterTree]
    simp only [(path_then ..).1]
    change fairPath (if h:plan.length=ss.length then _ else _) bits (fairNext colors bits off)=_
    simp only [dif_pos len,path_lift,fair_path_map];rfl
  have valid : m.valid P A 0 job.result.1:=by simpa [prefixOps,oneTrace] using raw.2.1
  have paid : init.gates+job.gates≤22*a.K+ss.length*(m.boundaryBill H+m.cursorBill):=by simpa [prefixOps,oneTrace] using raw.2.2
  dsimp only [output,RegisterMachine.initialize]
  rw [quota.1,tick.1,joint]
  refine ⟨congrArg (fun s=>((advance plan).2,s)) (Option.some.inj (congrArg Trail.out frames')).symm,valid,?_⟩
  change (registerPlan q bits ss N 0).gates+(normalizeClock q plan).gates+init.gates+job.gates≤_
  exact (by simpa only [Nat.add_assoc] using Nat.add_le_add (Nat.add_le_add quota.2 clockbill) paid)

end MatchingPTAS.Resources.Serial
