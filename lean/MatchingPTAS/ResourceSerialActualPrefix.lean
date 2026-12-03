import MatchingPTAS.ResourceSerialHorizonPrefix
import MatchingPTAS.ResourceOuterColors

/-! Start at the guessed horizon's real quota draws, pass through the public
vertex colors and the initial guard, then run exactly the physical prefix.
No time or distributional condition relates the horizon to the prefix. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap w v t : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

def RegisterMachine.boot (m : RegisterMachine a n cap w v) (colors : Vector (Vertices n) a.B) :=
  let f:=emptyStored (k:=a.K) (cap:=cap) (w:=w) colors
  let guard:=guardScan (f.denote (val m.one))
  WithGates.mk (if guard.result then some f else none) guard.gates

theorem RegisterMachine.boot_ok (m : RegisterMachine a n cap w v) (P : Record n→Prop) (A : ℕ)
    (colors : Vector (Vertices n) a.B) (positive : 0<val m.one)
    (limits : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ m.S<2^m.guardWidth) :
    let f:=emptyFrame (k:=a.K) (cap:=cap) (colors.map fun row=>row.rows.toFinset)
    let init:=m.boot colors
    m.dec init.result=(if frameGuard m.guardWidth f then some f else none) ∧ init.gates≤22*a.K ∧
      m.valid P A 0 init.result := by
  intro f init
  have grid : GridFrame (val m.one) A 0 m.S f:=grid_empty _
  have source : AllRows P f:=by intro j;simp [f,emptyFrame,fields,Box.rows]
  obtain ⟨sem,bill⟩:=numeric_guard_scan f grid positive limits.1 limits.2.1 (Nat.two_pow_pos _) limits.2.2
  have eq : m.dec init.result=(if frameGuard m.guardWidth f then some f else none):=by
    simp only [dec,init,boot,empty_stored]
    change (if (guardScan f).result then some _ else none).map _=_
    rw [sem];split <;> first | exact congrArg some (empty_stored ..) | rfl
  refine ⟨eq,?_,?_⟩
  · change (guardScan ((emptyStored (w:=w) colors).denote (val m.one))).gates≤_
    simpa [empty_stored] using bill
  · unfold valid;rw [eq];split
    · exact ⟨⟨by assumption,source⟩,grid⟩
    · exact ⟨trivial,trivial⟩

theorem RegisterMachine.actual_prefix (m : RegisterMachine a n cap w v) (P : Record n→Prop) (A H : ℕ)
    (model : m.Model P A H) (N : ℕ) (ss : List (Window a.K×Request)) (xs : List (Record n))
    (original : ∀x∈xs,P x) (words : WordTape t) (commands : ∀row∈ss,m.Command A (.boundary row.1))
    (room : (xs.length+1)*A<2^w)
    (guards : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ xs.length*A<2^m.guardWidth ∧ m.S<2^m.guardWidth) :
    let planCoins:=planTree N ss N le_rfl
    let plan:=fairPath planCoins words 0
    let pOffset:=fairNext planCoins words 0
    let index:=outerRowSlots a.seedTime
    let colors:=packedColorTree n a.seedTime index
    let cOffset:=fairNext colors words pOffset
    let sample:=fairPath (lotteryTree n ((List.finRange O).map a.seedTime)) words pOffset
    let init:=m.boot (storedOuter a.seedTime index sample)
    let ops:=prefixOps plan xs
    let job:=m.walk words ops init.result cOffset
    let actualColors:=fairPath colors words pOffset
    let f:=emptyFrame (k:=a.K) (cap:=cap) actualColors
    let old:=if frameGuard m.guardWidth f then some f else none
    let state:=trail (opsTree (a.code m.units) (frameGuard m.guardWidth) ops old) (repaired words) cOffset
    state=⟨some (m.dec job.result.1),job.result.2⟩ ∧ m.valid P A (xs.length*A) job.result.1 ∧
      init.gates+job.gates≤22*a.K+(xs.length*m.arrivalBill+ss.length*(m.boundaryBill H+m.cursorBill)) := by
  intro coins plan pOffset index colors cOffset sample init ops job actualColors f old state
  have support:=trail_supported coins (repaired words) 0 plan (congrArg Trail.out (repair_path coins words 0))
  change plan∈coins.law.support at support
  rw [show coins.law=drawPlan N ss from planTree_law N ss N le_rfl] at support
  have boot:=m.boot_ok P A (storedOuter a.seedTime index sample) model.positive ⟨guards.1,guards.2.1,guards.2.2.2⟩
  have same : m.dec init.result=old:=by
    apply boot.1.trans
    have frame:=initialized (n:=n) (k:=a.K) (cap:=cap) (w:=w) a.seedTime index words pOffset (val m.one)
    change (emptyStored (k:=a.K) (cap:=cap) (w:=w) (storedOuter a.seedTime index sample)).denote (val m.one)=f at frame
    rw [empty_stored] at frame
    change (if frameGuard m.guardWidth _ then some _ else none)=(if frameGuard m.guardWidth f then some f else none)
    rw [frame]
  have read:=m.horizon_prefix P A H model N ss plan support xs original init.result boot.2.2 words cOffset commands room guards
  exact ⟨(by change trail _ _ _=_;simpa only [same] using read.1),read.2.1,Nat.add_le_add boot.2.1 read.2.2⟩

end MatchingPTAS.Resources.Serial
