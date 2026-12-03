import MatchingPTAS.ResourceSerialStageRatio
import MatchingPTAS.ResourceSerialFixedMenu

namespace MatchingPTAS.Resources.Serial
open CausalCall Finset

noncomputable def configuredScale {O I W} {τ : ℚ} (p : ProgramRecipe O I W τ) {s M} (data : GeometryData p.spec s M)
    (q : ℕ) (j : Fin p.K) (i : ℕ) : Word q×Word q :=
  let v:=startSlot (priceSlots W τ) j
  let g:=installedKernel p j i
  let r:=stageScale (p.spec v) (data.base v) (data.ratio v) (data.numerator v) g.common i
  (fromNat q r.1,fromNat q r.2)

theorem configured_scales {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ) :
    ∃Q : ℕ,∀n h,let p:=t.program I n scoreDen;let Λ:=logBudget n h
      ∃s M,∃data:GeometryData p.spec s M,∀j i,
      let g:=installedKernel p j i
      let c:=configuredScale p data (Q*Λ) j i
      0<val c.2 ∧ g.increment/(g.common:ℚ)/g.candidate=(val c.1:ℚ)/(val c.2:ℚ) := by
  obtain ⟨s,M,H,geo⟩:=t.geometry_constants I scoreDen
  let base:=t.program I 0 scoreDen
  let cf:=fun j : Fin base.K=>(installedKernel base j 0).common
  let c:=univ.sup cf
  let Q:=(2*(s+s*(H+1)*M+1)+c+1)
  refine ⟨Q,?_⟩
  intro n h p Λ
  obtain ⟨⟨data⟩,st⟩:=geo n h
  refine ⟨s,M,data,?_⟩
  intro j i g words
  let v:=startSlot (priceSlots W τ) j
  let inner:=t.innerAt I (coords j).1 ((coords j).2.1.val-1)
  have small:g.common≤2^c:=(le_sup (f:=cf) (mem_univ j)).trans Nat.lt_two_pow_self.le
  have pos:0<g.common:=(scoreDen_valid inner.design.par.polynomial ((inner.scoreKernel scoreDen).inner)).1
  have P:0<Λ:=Nat.succ_pos _
  let r:=stageScale (p.spec v) (data.base v) (data.ratio v) (data.numerator v) g.common i
  obtain ⟨dp,nt,dt,eq⟩:=stage_scale p.spec s M H Λ c data st P v i g.common pos small
  change 0<r.2 at dp;change r.1<2^(Q*Λ) at nt;change r.2<2^(Q*Λ) at dt
  change 0<val (fromNat (Q*Λ) r.2) ∧ _=(val (fromNat (Q*Λ) r.1):ℚ)/(val (fromNat (Q*Λ) r.2):ℚ)
  rw [fromNat_val _ _ nt,fromNat_val _ _ dt]
  exact ⟨dp,eq⟩

end MatchingPTAS.Resources.Serial
