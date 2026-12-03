import MatchingPTAS.CausalFairStageBounds
import MatchingPTAS.CausalGuardedSuccess

/-! Enlarging the numerical guard to accommodate the physical registers
preserves the success probability of the structural program. The proof
uses the very same permitted commands and common integer grid. -/
noncomputable section
namespace MatchingPTAS.Resources

theorem complete_grid_guard {n k cap b : ℕ} (code : CopyCode n k cap b) (χ : PMF (Vector (Finset (Fin n)) b))
    (ss : List (Window k×Request)) (xs : List (Record n)) (D A S w : ℕ)
    (pd : 0<D) (da : D≤A) (d : D<2^w) (a : A<2^w) (stages : S<2^w) (load : xs.length*A<2^w)
    (safe : ∀z∈ss,Permitted code D A S z.1) :
    let M:=knownCopy code χ (frameGuard w) (drawPlan xs.length ss)
    let V:=knownCopy code χ shapeGuard (drawPlan xs.length ss)
    (M.read M.start xs).bind M.finish=(V.read V.start xs).bind V.finish := by
  intro M V
  let num:=copyProgram code χ (frameGuard w)
  let structural:=copyProgram code χ shapeGuard
  let plan:=drawPlan xs.length ss
  change ((quotaMachine num plan).read (quotaMachine num plan).start xs).bind (quotaMachine num plan).finish =
    ((quotaMachine structural plan).read (quotaMachine structural plan).start xs).bind (quotaMachine structural plan).finish
  rw [quota_clock_output num ss xs,quota_clock_output structural ss xs]
  rw [←PMF.bindOnSupport_eq_bind,←PMF.bindOnSupport_eq_bind]
  apply congrArg (PMF.bindOnSupport _)
  funext plan supported
  let ops:=blockTrace plan xs
  have windows:=(drawnPlan_spec ss xs.length plan supported).1
  have valid : ∀o∈ops,safeOp code D A S o:=by
    intro o ho
    cases o with
    | arrival _ _=>trivial
    | boundary j=>
      obtain ⟨z,h,eq⟩:=List.mem_map.mp (windows ▸ boundary_mem plan xs ho)
      exact eq ▸ safe z h
  have count : (ops.map clockCost).sum=xs.length:=by
    have eq:(clockCost : Op (Window k) (Record n) → ℕ)=Op.cost 1 0:=by funext o;cases o <;> rfl
    rw [eq];simpa only [Nat.mul_one,Nat.mul_zero,Nat.add_zero] using trace_cost plan xs 1 0
  have first (z : Vector (Finset (Fin n)) b) :
      frameGuard w (emptyFrame (k:=k) (cap:=cap) z)=shapeGuard (emptyFrame z):=
    guard_same _ (grid_empty (D:=D) (A:=A) (U:=0) (S:=S) z) pd d a (by positivity) stages
  have init : num.start=structural.start:=by
    change χ.map _=χ.map _
    congr 1
    funext z
    dsimp only
    rw [first z]
  have grid : ∀z∈structural.start.support,optionGrid D A 0 S z:=by
    intro z hz
    obtain ⟨c,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hz
    change optionGrid D A 0 S (if shapeGuard (emptyFrame (k:=k) (cap:=cap) c) then some (emptyFrame c) else none)
    split <;> first | apply grid_empty | trivial
  change (evalOps num num.start ops).bind num.finish=(evalOps structural structural.start ops).bind structural.finish
  rw [init,precision_guard_law code χ ops valid structural.start grid pd da d a stages (by simpa [count] using load)]
  rfl

end MatchingPTAS.Resources

namespace MatchingPTAS.CausalCall
open Resources UnknownLength WeightBlocks

theorem TuningInput.guard_success_above {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ) :
    ∃Q : ℕ,∀q : ℕ,Q≤q → ∀ {n : ℕ},0<n → ∀h : ℕ,∀G : GraphInput n,∀unit : Record n → ℕ,∀ε : ℝ,
      let a:=t.program I n scoreDen
      let cap:=t.capacity I n
      (a.run (cap:=cap) G.records.card (q*(logBudget n h)^2) unit).successProbability G ε=
        (a.runGuard (cap:=cap) G.records.card unit shapeGuard).successProbability G ε := by
  obtain ⟨H,Q,grid⟩:=t.fair_stage_bounds I
  refine ⟨Q,?_⟩
  intro q above n hn h G unit ε a cap
  obtain ⟨D,A,pd,da,df,af,load,sf,per,_⟩:=grid n h hn unit
  let Λ:=logBudget n h
  have widen : 2^(Q*Λ^2)≤2^(q*Λ^2):=Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ above)
  apply congrArg (fun p : PMF (Finset (Edge n))=>p.toOuterMeasure {M|G.good ε M})
  unfold OnePass.output
  apply WeightSparseBank.on_support_public
  intro xs seen
  have size : xs.length=G.records.card:=by simpa using ((G.uniformOrder_support _).mp seen).length_eq
  have length : xs.length≤n^2:=by rw [size,records_card,pow_two];exact edge_count_cap G
  rw [←size]
  exact complete_grid_guard (a.code (cap:=cap) unit) (physicalColors n a.seedTime) a.schedule xs D A (H*Λ) (q*Λ^2)
    pd da (df.trans_le widen) (af.trans_le widen) (sf.trans_le widen)
    ((Nat.mul_le_mul_right A length).trans_lt (load.trans_le widen)) per

end MatchingPTAS.CausalCall
