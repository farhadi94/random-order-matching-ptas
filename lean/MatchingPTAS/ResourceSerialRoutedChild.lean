import MatchingPTAS.ResourceSerialRecipeScope
import MatchingPTAS.ResourceSerialConfiguredBill
import MatchingPTAS.WeightRoutedChildStep

/-! Interface to the unknown-horizon and weight-class banks on real
bounded-integer substreams. Both distributions return the physical clock. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall WeightBlocks UnknownLength
variable {O I W n cap w v : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

theorem RegisterMachine.routed_child (m : RegisterMachine a n cap w v) (b A H q N t S peak width : ℕ)
    (model : ∀G : GraphInput n,IntegerInput G (b^b)→m.Model (GoodLabel G (b^b)) A H)
    (positive : 0<q) (fit : N<2^q)
    (ss : List (Window a.K×Request)) (commands : ∀row∈ss,m.Command A (.boundary row.1))
    (space : n^2*A+A<2^w) (guard : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ n^2*A<2^m.guardWidth ∧ m.S<2^m.guardWidth)
    (rates : Bounds (a.code (cap:=cap) m.units) width) (quotas : requestsFit ss width)
    (pub : (packedColorTree n a.seedTime (outerRowSlots a.seedTime)).widthBound width) :
    let cols:=packedColorTree n a.seedTime (outerRowSlots a.seedTime)
    let E:=fairLabeled (a.code (cap:=cap) m.units) (frameGuard m.guardWidth) cols ss N t
    let a₀:=ss.length*(N*(5*q)+6*q)+ss.length*(6*q)+22*a.K+ss.length*(m.boundaryBill H+m.cursorBill)+
      (ss.length*(a.K*cap+a.K)+a.B*n+ss.length*N)*((t+1)*(2*(6*(width+1)+1)))
    let a₁:=(1+ss.length)*(6*q)+m.arrivalBill+ss.length*(m.boundaryBill H+m.cursorBill)+
          (1+ss.length)*(a.K*cap+a.K)*((t+1)*(2*(6*(m.rateWidth+1)+1)))
    RoutedChild (b:=b) E (fun _=>S) (m.startCharge q t N S peak ss) (m.childUpdate q t S peak) S (max a₀ a₁) peak :=by
  intro colors E a₀ a₁
  let empty : GraphInput n:=⟨∅,fun _=>1,fun _ _=>by decide⟩
  have mm:=model empty (by intro e he;exact False.elim (by simpa [empty] using he))
  have start:=m.start_charge (GoodLabel empty (b^b)) A H q N S peak t width mm positive fit ss commands
    (by omega) ⟨guard.1,guard.2.1,guard.2.2.2⟩ rates quotas pub
  refine ⟨start.1,?_,fun _ _ _ _ _ _ _=>le_rfl,?_⟩
  · intro r hr;obtain ⟨lo,paid,hi⟩:=start.2 r hr
    exact ⟨lo.le,paid.trans (le_max_left ..),hi.le⟩
  · intro G weight xs size original s reached x hx
    obtain ⟨room,guards⟩:=m.simple_limits A space guard xs (by simpa [pow_two] using size)
    have physical : ∀e∈xs++[x],GoodLabel G (b^b) e:=by
      intro r hr;rcases List.mem_append.mp hr with z|z
      · exact original r z
      · rw [List.mem_singleton.mp z];exact hx
    have send:=m.supported_update (GoodLabel G (b^b)) A H q N t S peak (model G weight)
      positive fit ss xs x physical commands room guards s reached
    refine ⟨send.1,?_⟩
    intro r hr;obtain ⟨lo,paid,hi⟩:=send.2 r hr
    exact ⟨lo.le,paid.trans (le_max_right ..),hi.le⟩

end MatchingPTAS.Resources.Serial
