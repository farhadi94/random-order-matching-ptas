import MatchingPTAS.ResourceSerialRegisterTrace
import MatchingPTAS.ResourceSerialFrameInit
import MatchingPTAS.ResourceFairReachGrid

/-! Concrete subtrace for the publicly guessed horizon, including a copy
retired before a single record or before the first positive quota ends. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {O I W n cap w v t : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

def arrivedLabel {J X : Type} : Op J X→Option X
  | .arrival _ x=>some x
  | _=>none

theorem prefix_labels {J X : Type} (plan : List (J×ℕ)) (xs : List X) :
    (prefixOps plan xs).filterMap arrivedLabel=xs := by
  have none (js : List J) : (entryOps (X:=X) js).filterMap arrivedLabel=[]:=by
    induction js with
    | nil=>rfl
    | cons j js ih=>simpa only [entryOps,List.map_cons,List.filterMap_cons,arrivedLabel] using ih
  have walk (pc : ClockPC J) : (oneTrace pc xs).filterMap arrivedLabel=xs:=by
    induction xs generalizing pc with
    | nil=>rfl
    | cons y ys ih=>simp [oneTrace,arrivedLabel,List.filterMap_append,none,ih]
  simp [prefixOps,List.filterMap_append,none,walk]

theorem prefix_cost {k} (plan : List (Window k×ℕ)) (xs : List (Record n)) (arrival boundary : ℕ) :
    ((prefixOps plan xs).map (Op.cost arrival boundary)).sum≤xs.length*arrival+plan.length*boundary := by
  have amount (ops : List (Operation n k)) : (ops.map clockCost).sum≤ops.length ∧
      (ops.map (Op.cost arrival boundary)).sum=(ops.map clockCost).sum*arrival+(ops.length-(ops.map clockCost).sum)*boundary:=by
    induction ops with
    | nil=>simp
    | cons op ops ih=>
      cases op with
      | boundary j=>
        simp only [List.map_cons,List.sum_cons,List.length_cons,clockCost,Op.cost,Nat.zero_add]
        have sub:ops.length+1-(ops.map clockCost).sum=ops.length-(ops.map clockCost).sum+1:=by omega
        rw [sub,ih.2,Nat.add_mul];constructor <;> omega
      | arrival j x=>
        have sub:ops.length+1-(1+(ops.map clockCost).sum)=ops.length-(ops.map clockCost).sum:=by omega
        simp only [List.map_cons,List.sum_cons,List.length_cons,clockCost,Op.cost,ih.2,Nat.add_mul,Nat.one_mul,sub];
        constructor <;> omega
  have z:=amount (prefixOps plan xs)
  rw [z.2,prefix_arrival_count]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by have:=prefixOps_length plan xs;omega)) _

theorem RegisterMachine.horizon_prefix (m : RegisterMachine a n cap w v) (P : Record n→Prop) (A H : ℕ)
    (model : m.Model P A H) (N : ℕ) (ss : List (Window a.K×Request)) (plan : List (Window a.K×ℕ))
    (drawn : plan∈(drawPlan N ss).support) (xs : List (Record n)) (original : ∀x∈xs,P x)
    (old : Option (StoredFrame n a.K cap a.B w)) (valid : m.valid P A 0 old) (bits : WordTape t) (off : ℕ)
    (commands : ∀row∈ss,m.Command A (.boundary row.1))
    (room : (xs.length+1)*A<2^w)
    (guards : val m.one<2^m.guardWidth ∧ A<2^m.guardWidth ∧ xs.length*A<2^m.guardWidth ∧ m.S<2^m.guardWidth) :
    let code:=a.code (cap:=cap) m.units
    let ops:=prefixOps plan xs
    let job:=m.walk bits ops old off
    let state:=trail (opsTree code (frameGuard m.guardWidth) ops (m.dec old)) (repaired bits) off
    state=⟨some (m.dec job.result.1),job.result.2⟩ ∧ m.valid P A (xs.length*A) job.result.1 ∧
      job.gates≤xs.length*m.arrivalBill+ss.length*(m.boundaryBill H+m.cursorBill) := by
  intro code ops job state
  have order:=(drawnPlan_spec ss N plan drawn).1
  have num : plan.length=ss.length:=by simpa using congrArg List.length order
  have allowed (entry : Window a.K×ℕ) (h:entry∈plan) : m.Command A (.boundary entry.1):=by
    have h':entry.1∈ss.map Prod.fst:=order ▸ List.mem_map_of_mem h
    obtain ⟨row,old,eq⟩:=List.mem_map.mp h';exact eq ▸ commands row old
  have enabled: ∀o∈ops,m.Command A o:=by
    have scope:=prefix_scope plan xs (fun win=>m.Command A (.boundary win)) allowed
    intro o ho;cases o <;> exact scope _ ho
  have origin (o) (ho:o∈ops) : validOp P o:=by
    intro win x eq
    have mem:x∈(prefixOps plan xs).filterMap arrivedLabel:=List.mem_filterMap.mpr ⟨o,ho,by rw [eq];rfl⟩
    exact original _ (prefix_labels plan xs ▸ mem)
  obtain ⟨same,legal,bill⟩:=m.prefix_run P A H 0 model ops old valid bits off enabled origin
    (by simpa [ops,prefix_arrival_count] using room) (by simpa [ops,prefix_arrival_count] using guards)
  refine ⟨same,by simpa [ops,prefix_arrival_count] using legal,bill.trans ?_⟩
  simpa [num] using prefix_cost plan xs m.arrivalBill (m.boundaryBill H+m.cursorBill)

end MatchingPTAS.Resources.Serial
