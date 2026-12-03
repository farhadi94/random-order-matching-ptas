import MatchingPTAS.ResourceFairReachGrid
import MatchingPTAS.CausalGuardedProgram
import MatchingPTAS.CausalConfiguredFair

/-! Simultaneous common-grid, stage-address and intermediate load bounds
on all prefixes of all supported known-horizon guesses. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Acquisition OuterCut
variable {W : ℕ} {τ : ℚ}

private theorem kernel_values (a : InnerTuning) (i : Fin (a.design.par.support+1)) :
    (a.scoreKernel scoreDen).polynomialValues[i.val]=a.design.par.polynomial.eval (i.val:ℚ) := by
  change (Vector.ofFn (fun j : Fin (a.design.par.support+1)=>a.design.par.polynomial.eval (j.val:ℚ)))[i.val]=_
  simp only [Vector.getElem_ofFn]

theorem TuningInput.fair_stage_parameters (t : TuningInput W τ) (I : ℕ) :
    ∃H Q : ℕ,∀n h : ℕ,0<n → ∀unit : Record n→ℕ,
      let a:=t.program I n scoreDen
      let Λ:=logBudget n h
      let width:=Q*Λ^2
      let D:=(gridFactors a.spec (fun j=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2) (a.code (cap:=t.capacity I n) unit).group).prod
      ∃A : ℕ,(∀j,(a.spec j).stages≤H*Λ) ∧ 0<D ∧ D≤A ∧ D<2^width ∧ A<2^width ∧ n^2*A<2^width ∧ H*Λ<2^width ∧
        (∀z∈a.schedule,Permitted (a.code (cap:=t.capacity I n) unit) D A (H*Λ) z.1) ∧
        ∀N retry Q' : ℕ,∀xs : List (Record n),
          let machine:=(t.fairLabeled I n h Q' N retry unit).core
          ∀st∈(machine.read machine.start xs).support,
            optionGrid D A (xs.length*A) (H*Λ) st.2 := by
  let O:=outerRounds t.gain
  let k:=numSlots O I W τ
  let y:=fun (j : Fin k)=>t.innerAt I (coords j).1 ((coords j).2.1.val-1)
  let ker:=fun j=>(y j).scoreKernel scoreDen
  let P:=fun j=>(y j).design.par.polynomial
  let C:=fun j=>scoreDen_valid (P j) (ker j).inner
  let coef:=fun j=>(C j).2.2.choose
  let D₀:=univ.sup (fun j=>(ker j).support)
  let mag:=fun j=>(ker j).common+(ker j).support+1+coef j
  let c:=univ.sup mag
  have table (j) : 0<(ker j).common ∧ (ker j).common≤2^c ∧ (ker j).support≤D₀ ∧
      (ker j).support+1≤2^c ∧ coef j≤2^c := by
    have size : mag j≤2^c := (le_sup (f:=mag) (mem_univ j)).trans (Nat.lt_two_pow_self.le)
    dsimp only [mag] at size
    exact ⟨(C j).1,by omega,le_sup (f:=fun j=>(ker j).support) (mem_univ j),by omega,by omega⟩
  obtain ⟨s,M,H,geometry⟩:=t.geometry_constants I scoreDen
  let V:=t.capacityFactor I+1
  let R:=guardExponent s M H (V+0+2) c D₀
  refine ⟨H,2*R*k*H+4*R+2,?_⟩
  intro n h hn unit a Λ width gridD
  let cap:=t.capacity I n
  have pΛ : 0<Λ:=Nat.succ_pos _
  have ids : n≤2^Λ := Nat.le_of_lt <| (Nat.lt_pow_succ_log_self (by decide : 1<2) n).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [Λ,logBudget];omega))
  obtain ⟨⟨data⟩,stages⟩:=geometry n h
  have mem : cap≤V*n*Λ^0 := by simpa [cap,V] using t.capacity_linear I n hn
  let base:=configured (priceSlots W τ) (a.baseCode (cap:=cap) unit) a.edgeTest
  let E:=2^(R*Λ)
  let D:=(gridFactors a.spec ker base.group).prod
  let A:=E*E*E*D
  have calcBound j z (pos : 0<z) (v : Fin n) (rows : List (Record n)) (f) :=
    (C j).2.2.choose_spec (ker j) z rows v f rfl rfl (kernel_values (y j)) pos
  obtain ⟨values,nums,counts,card⟩:=geometric_guard_inputs base a.spec ker s M H (V+0+2) c D₀ Λ data pΛ stages
    (cap_log cap n V 0 Λ pΛ ids mem) coef table calcBound
  have sz:=factor_budget base a.spec ker R H Λ (fun j=>stages _) (fun j i hi=>by
    have ok:=values j i hi;exact ⟨ok.1,ok.2.1,ok.2.2.1⟩)
  have wb:=numerical_budget k H R Λ pΛ D sz.2
  have edges : n^2≤E:=by
    have e:=Nat.pow_le_pow_left ids 2;rw [←pow_mul,Nat.mul_comm Λ 2] at e;exact e.trans card
  have perm (z) (hz:z∈a.schedule) : Permitted (a.code (cap:=cap) unit) D A (H*Λ) z.1 := by
    have small:=command_permitted a.spec I (priceSlots W τ) (H*Λ) _ _ stages z hz
    have big:=command_permitted a.spec I (priceSlots W τ) E _ _ (fun j=>(stages j).trans counts) z hz
    have numeric:=actual_permitted base a.spec ker (priceCallback a.recipes unit) E
      (fun j i hi=>by have ok:=values j i hi;exact ⟨ok.1,ok.2.2.2.2.1,ok.2.2.2.1,ok.2.2.2.2.2⟩) nums sz.1 z.1 big
    exact separately_permitted _ a.spec _ numeric small
  refine ⟨A,stages,sz.1,wb.1,wb.2.1,wb.2.2.1,(Nat.mul_le_mul_right A edges).trans_lt wb.2.2.2.1,
    counts.trans_lt wb.2.2.2.2,perm,?_⟩
  intro N retry Q' xs mach
  exact fair_reached_grid (a.code (cap:=cap) unit) _ _ a.schedule N retry xs perm sz.1 wb.1

theorem TuningInput.fair_stage_bounds (t : TuningInput W τ) (I : ℕ) :
    ∃H Q : ℕ,∀n h : ℕ,0<n → ∀unit : Record n→ℕ,
      let a:=t.program I n scoreDen
      let Λ:=logBudget n h
      let width:=Q*Λ^2
      ∃D A : ℕ,0<D ∧ D≤A ∧ D<2^width ∧ A<2^width ∧ n^2*A<2^width ∧ H*Λ<2^width ∧
        (∀z∈a.schedule,Permitted (a.code (cap:=t.capacity I n) unit) D A (H*Λ) z.1) ∧
        ∀N retry Q' : ℕ,∀xs : List (Record n),
          let machine:=(t.fairLabeled I n h Q' N retry unit).core
          ∀st∈(machine.read machine.start xs).support,
            optionGrid D A (xs.length*A) (H*Λ) st.2 := by
  obtain ⟨H,Q,all⟩:=t.fair_stage_parameters I
  refine ⟨H,Q,?_⟩
  intro n h hn unit a Λ width
  let D:=(gridFactors a.spec (fun j=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2) (a.code (cap:=t.capacity I n) unit).group).prod
  obtain ⟨A,ha⟩:=all n h hn unit
  exact ⟨D,A,ha.2⟩

end MatchingPTAS.CausalCall
