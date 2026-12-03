import MatchingPTAS.CausalGeometryConstants
import MatchingPTAS.CausalArchiveCapacity
import MatchingPTAS.SmallBranchSpace
import MatchingPTAS.WeightKnownLabels
import MatchingPTAS.ResourceTotalSpace

/-! Persistent space of the fully specified large-rank known-length copy.
The horizon and the confidence level are arbitrary. No individual-branch
storage hypothesis is required. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength WeightBlocks OuterCut
variable {W : ℕ} {τ : ℚ} (t : TuningInput W τ)

def TuningInput.labeled (I n h Q N : ℕ) (unit : Record n→ℕ) : Labeled n :=
  let a:=t.program I n scoreDen
  labeledKnown (a.code (cap:=t.capacity I n) unit) (physicalColors n a.seedTime)
    (frameGuard (Q*logBudget n h^2)) (drawPlan N a.schedule)

theorem TuningInput.known_space (I Q : ℕ) :
    ∃Z : ℕ,∀ n h B N : ℕ,0<n → N≤n*n → ∀unit : Record n→ℕ,
    let M:=(t.labeled I n h Q N unit).core
    let Λ:=logBudget n h
    Nonempty (InputStates M B (n*n) ↪ Fin (2^(Z*n*Λ^4*(B+Λ)))) := by
  obtain ⟨s,M,H,all⟩:=t.geometry_constants I scoreDen
  let a0:=t.program I 0 scoreDen
  let k:=a0.K
  let b:=a0.B
  let J:=k*(4*H+2)+3
  let A:=t.capacityFactor I+1+Q
  refine ⟨40*(k+b+1)*(A+1)+3*(J+1)^2,?_⟩
  intro n h B N hn bound unit machine Λ
  let a:=t.program I n scoreDen
  let cap:=t.capacity I n
  let q:=J*Λ
  have pos : 0<Λ := Nat.succ_pos _
  have ids : n≤2^Λ := Nat.le_of_lt <| (Nat.lt_pow_succ_log_self (by decide : 1<2) n).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [Λ,logBudget];omega))
  have lim : cap≤A*n*Λ^0 := by
    rw [pow_zero,mul_one];exact (t.capacity_linear I n hn).trans (Nat.mul_le_mul_right n (by dsimp [A];omega))
  have stages:=(all n h).2
  have sub:=CausalCommandPlan.program_sublist I (priceSlots W τ) (fun j=>(a.spec j).stages)
    (fun j=>(a.spec j).initial) (fun j=>(a.spec j).inverseRate)
  have size:=scheduled_bound (List.finRange a.K) (fun j=>(a.spec j).stages) (fun j=>(a.spec j).initial) (fun j=>(a.spec j).inverseRate)
    (H*Λ) (fun j _=>stages j)
  simp only [List.length_finRange] at size
  have len : a.schedule.length≤q := by
    have l:=sub.length_le.trans size
    have s : 4*(H*Λ)+2≤(4*H+2)*Λ := by nlinarith only [pos]
    have r:=Nat.mul_le_mul_left k s
    change a.schedule.length≤k*(4*(H*Λ)+2) at l
    dsimp only [q,J];nlinarith only [l,r]
  have quota : N<2^q := by
    have e : 2*Λ+1≤q := (show 2*Λ+1≤3*Λ by omega).trans (Nat.mul_le_mul_right Λ (by dsimp [J];omega))
    have hr:=Nat.pow_le_pow_right (by decide : 0<2) e
    rw [pow_succ,Nat.mul_comm 2 Λ,pow_mul] at hr
    have square:=Nat.mul_le_mul ids ids
    have positive : 0<(2^Λ)^2 := by positivity
    nlinarith only [bound,square,hr,positive]
  obtain ⟨bits,pay,⟨encode⟩⟩:=known_copy_resource (B:=B) a.schedule N (a.code (cap:=cap) unit) (physicalColors n a.seedTime)
    Λ A 0 2 J Λ ids (len.trans (Nat.lt_two_pow_self.le)) quota hn pos le_rfl lim
    (Nat.mul_le_mul_right (Λ^2) (show Q≤A by dsimp [A];omega)) len le_rfl
  let toReach : InputStates machine B (n*n) ↪ {v : machine.State //
      ∃xs : List (Record n),(∀r∈xs,recordBound B r) ∧ v∈(machine.read machine.start xs).support} :=
    { toFun:=fun v=>⟨v.1,by obtain ⟨xs,_,good,seen⟩:=v.2;exact ⟨xs,good,seen⟩⟩
      inj' := by
        intro u v eq
        exact Subtype.ext (Subtype.mk.inj eq) }
  exact ⟨(toReach.trans encode).trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) pay))⟩

end MatchingPTAS.CausalCall
