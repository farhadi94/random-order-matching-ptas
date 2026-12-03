import MatchingPTAS.CausalGeometryConstants
import MatchingPTAS.CausalArchiveCapacity
import MatchingPTAS.ResourcePrescribedGuard

/-! A public quadratic-in-logarithm guard suffices for the actual numerical
controller on every physical stream, with its own polynomial score tables. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Acquisition OuterCut
variable {W : ℕ} {τ : ℚ} (t : TuningInput W τ)

private theorem score_lookup (a : InnerTuning) (i : Fin (a.design.par.support+1)) :
    (a.scoreKernel scoreDen).polynomialValues[i.val]=a.design.par.polynomial.eval (i.val:ℚ) := by
  change (Vector.ofFn (fun j : Fin (a.design.par.support+1)=>a.design.par.polynomial.eval (j.val:ℚ)))[i.val]=_
  simp only [Vector.getElem_ofFn]

theorem TuningInput.guard_law (I : ℕ) :
    ∃Q : ℕ,∀ {n : ℕ} (hn : 0<n) (h : ℕ) (xs : List (Record n)) (edges : xs.length≤n^2)
      (unit : Record n→ℕ),
    let a:=t.program I n scoreDen
    let cap:=t.capacity I n
    let width:=Q*(logBudget n h)^2
    let guarded:=a.run (cap:=cap) xs.length width unit
    let structural:=knownCopy (a.code (cap:=cap) unit) (physicalColors n a.seedTime) shapeGuard (drawPlan xs.length a.schedule)
    (guarded.read guarded.start xs).bind guarded.finish=(structural.read structural.start xs).bind structural.finish := by
  let O:=outerRounds t.gain
  let k:=numSlots O I W τ
  let y:=fun (j : Fin k)=>t.innerAt I (coords j).1 ((coords j).2.1.val-1)
  let ker:=fun j=>(y j).scoreKernel scoreDen
  let P:=fun j=>(y j).design.par.polynomial
  let C:=fun j=>scoreDen_valid (P j) (ker j).inner
  let coef:=fun j=>(C j).2.2.choose
  let D:=univ.sup (fun j=>(ker j).support)
  let mag:=fun j=>(ker j).common+(ker j).support+1+coef j
  let c:=univ.sup mag
  have table (j) : 0<(ker j).common ∧ (ker j).common≤2^c ∧ (ker j).support≤D ∧
      (ker j).support+1≤2^c ∧ coef j≤2^c := by
    have size : mag j≤2^c := (le_sup (f:=mag) (mem_univ j)).trans (Nat.lt_two_pow_self.le)
    dsimp only [mag] at size
    exact ⟨(C j).1,by omega,le_sup (f:=fun j=>(ker j).support) (mem_univ j),by omega,by omega⟩
  obtain ⟨s,M,H,geometry⟩:=t.geometry_constants I scoreDen
  let A:=t.capacityFactor I+1
  let R:=guardExponent s M H (A+0+2) c D
  refine ⟨2*R*k*H+4*R+2,?_⟩
  intro n hn h xs edges unit a cap width guarded structural
  let Λ:=logBudget n h
  have pΛ : 0<Λ := Nat.succ_pos _
  have ids : n≤2^Λ := Nat.le_of_lt <| (Nat.lt_pow_succ_log_self (by decide : 1<2) n).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [Λ,logBudget];omega))
  obtain ⟨⟨data⟩,stages⟩:=geometry n h
  have mem : cap≤A*n*Λ^0 := by simpa [cap,A] using t.capacity_linear I n hn
  let code:=configured (priceSlots W τ) (a.baseCode (cap:=cap) unit) a.edgeTest
  have law:=prescribed_guard_law code a.spec ker a.recipes unit s M H A 0 c D Λ data pΛ ids stages mem P coef
    (fun j=>(C j).2.2.choose_spec) table (fun j i=>score_lookup (y j) i) (physicalColors n a.seedTime) I (priceSlots W τ) xs edges
  exact law

end MatchingPTAS.CausalCall
