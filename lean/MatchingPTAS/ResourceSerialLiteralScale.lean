import MatchingPTAS.ResourceSerialConfiguredScale
import MatchingPTAS.ResourceSerialLiteralGeometry

namespace MatchingPTAS.Resources.Serial
open CausalCall Finset

theorem configured_literal_scales {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ) :
    ∃s M H c,∃fixed : GeometryData (t.program I 0 scoreDen).spec s M,
      ∀n h,let p:=t.program I n scoreDen;let Λ:=logBudget n h
      let Q:=2*(s+s*(H+1)*M+1)+c+1
      let data:=literalGeometry t I n scoreDen fixed
      (∀v,(p.spec v).stages≤H*Λ) ∧ ∀j i,
      let g:=installedKernel p j i;let f:=configuredScale p data (Q*Λ) j i
      0<g.common ∧ g.common≤2^c ∧ 0<val f.2 ∧ g.increment/(g.common:ℚ)/g.candidate=(val f.1:ℚ)/(val f.2:ℚ) := by
  obtain ⟨s,M,H,geo⟩:=t.geometry_constants I scoreDen
  let base:=t.program I 0 scoreDen
  let cf:=fun j : Fin base.K=>(installedKernel base j 0).common
  let c:=univ.sup cf
  let Q:=(2*(s+s*(H+1)*M+1)+c+1)
  obtain ⟨⟨fixed⟩,_⟩:=geo 0 0
  refine ⟨s,M,H,c,fixed,?_⟩
  intro n h p Λ _ data
  obtain ⟨_,st⟩:=geo n h
  refine ⟨st,?_⟩
  intro j i g words
  let v:=startSlot (priceSlots W τ) j
  let inner:=t.innerAt I (coords j).1 ((coords j).2.1.val-1)
  have small:g.common≤2^c:=(le_sup (f:=cf) (mem_univ j)).trans Nat.lt_two_pow_self.le
  have pos:0<g.common:=(scoreDen_valid inner.design.par.polynomial ((inner.scoreKernel scoreDen).inner)).1
  have P:0<Λ:=Nat.succ_pos _
  let r:=stageScale (p.spec v) (data.base v) (data.ratio v) (data.numerator v) g.common i
  obtain ⟨dp,nt,dt,eq⟩:=stage_scale p.spec s M H Λ c data st P v i g.common pos small
  change 0<r.2 at dp;change r.1<2^(Q*Λ) at nt;change r.2<2^(Q*Λ) at dt
  refine ⟨pos,small,?_⟩
  change 0<val (fromNat (Q*Λ) r.2) ∧ _=(val (fromNat (Q*Λ) r.1):ℚ)/(val (fromNat (Q*Λ) r.2):ℚ)
  rw [fromNat_val _ _ nt,fromNat_val _ _ dt]
  exact ⟨dp,eq⟩

end MatchingPTAS.Resources.Serial
