import MatchingPTAS.ResourceSerialActualPrefix
import MatchingPTAS.ResourceSerialQuotaInit

/-! On every sequence of fair words, the costed register interpreter and
the true finite-prefix transition kernel return the same physical payload. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap w v t : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

theorem RegisterMachine.prefix_payload (m : RegisterMachine a n cap w v) (P : Record n→Prop) (A H : ℕ)
    (model : m.Model P A H) (N : ℕ) (ss : List (Window a.K×Request)) (xs : List (Record n))
    (original : ∀x∈xs,P x) (words : WordTape t) (commands : ∀row∈ss,m.Command A (.boundary row.1))
    (room : (xs.length+1)*A<2^w)
    (guards : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ xs.length*A<2^m.guardWidth ∧ m.S<2^m.guardWidth) :
    let coins:=planTree N ss N le_rfl
    let plan:=fairPath coins words 0
    let pOffset:=fairNext coins words 0
    let index:=outerRowSlots a.seedTime
    let colors:=packedColorTree n a.seedTime index
    let cOffset:=fairNext colors words pOffset
    let sample:=fairPath (lotteryTree n ((List.finRange O).map a.seedTime)) words pOffset
    let init:=m.boot (storedOuter a.seedTime index sample)
    let job:=m.walk words (prefixOps plan xs) init.result cOffset
    let code:=a.code (cap:=cap) m.units
    let tree:=prefixTree code (frameGuard m.guardWidth) colors ss N xs
    m.dec job.result.1=fairPath tree words 0 ∧ job.result.2=fairNext tree words 0 ∧
    init.gates+job.gates≤22*a.K+(xs.length*m.arrivalBill+ss.length*(m.boundaryBill H+m.cursorBill)) :=by
  intro coins plan pOffset index colors cOffset sample init job code tree
  let χ:=fairPath colors words pOffset
  let s:=emptyFrame (k:=a.K) (cap:=cap) χ
  let old:=if frameGuard m.guardWidth s then some s else none
  let actual:=opsTree code (frameGuard m.guardWidth) (prefixOps plan xs) old
  have read:=m.actual_prefix P A H model N ss xs original words commands room guards
  have value:trail actual (repaired words) cOffset=⟨some (m.dec job.result.1),job.result.2⟩:=read.1
  rw [repair_path] at value
  have out: m.dec job.result.1=fairPath actual words cOffset:=(Option.some.inj (congrArg Trail.out value)).symm
  have endAt : job.result.2=fairNext actual words cOffset:=(congrArg Trail.next value).symm
  have support:=trail_supported coins (repaired words) 0 plan (congrArg Trail.out (repair_path coins words 0))
  rw [show coins.law=drawPlan N ss from planTree_law N ss N le_rfl] at support
  have sz : plan.length=ss.length:=by simpa using congrArg List.length (drawnPlan_spec ss N plan support).1
  have same : fairPath tree words 0=fairPath actual words cOffset ∧ fairNext tree words 0=fairNext actual words cOffset:=by
    dsimp only [tree,prefixTree]
    simp only [(path_then ..).1,(path_then ..).2]
    change fairPath (if h:plan.length=ss.length then _ else _) words cOffset=fairPath actual words cOffset ∧
      fairNext (if h:plan.length=ss.length then _ else _) words cOffset=fairNext actual words cOffset
    simp only [dif_pos sz,path_lift,next_lift];exact ⟨rfl,rfl⟩
  exact ⟨out.trans same.1.symm,endAt.trans same.2.symm,read.2.2⟩

end MatchingPTAS.Resources.Serial
