import MatchingPTAS.ResourceSerialPublicStage
import MatchingPTAS.ResourceSerialScaleTable
import MatchingPTAS.ResourceSerialConfiguredScale
import MatchingPTAS.ResourceSerialLoopRegister

namespace MatchingPTAS.Resources.Serial
open CausalCall

def packScale {w t} (q : ℕ) (amount : PositiveRatio) (A B : Word w) (r : Word t) (C : ℕ) :=
  scaleFields (fromNat q amount.top) (fromNat q amount.bot) (resizeWord q A)
    (resizeWord q B) (resizeWord q r) (fromNat q C)

theorem pack_scale {w t} (q : ℕ) (x Y : PositiveRatio) (a b : Word w) (r : Word t) (C : ℕ)
    (top:val a=Y.top) (bot:val b=Y.bot) (rpos:0<val r) (cpos:0<C)
    (num:x.top*Y.bot*val r<2^q) (den:x.bot*Y.top*C<2^q) :
    let out:=packScale q x a b r C
    out.result=(fromNat q (x.top*Y.bot*val r),fromNat q (x.bot*Y.top*C)) ∧
    out.gates≤4*(q*(10*(q+q))) := by
  intro out
  have first {a b c : ℕ} (p:0<a) (r:0<b) (s:0<c) (h:a*b*c<2^q):
      a<2^q ∧ b<2^q ∧ c<2^q:=by
    have m:=Nat.le_mul_of_pos_right (a*b) s
    exact ⟨(Nat.le_mul_of_pos_right a r).trans_lt (m.trans_lt h),
      (Nat.le_mul_of_pos_left b p).trans_lt (m.trans_lt h),
      (Nat.le_mul_of_pos_left c (Nat.mul_pos p r)).trans_lt h⟩
  obtain ⟨nt,db,ir⟩:=first x.positiveTop Y.positiveBot rpos num
  obtain ⟨dt,da,cr⟩:=first x.positiveBot Y.positiveTop cpos den
  have ea:val (resizeWord q a)=Y.top:=(resize_word _ _ (by rwa [top])).trans top
  have eb:val (resizeWord q b)=Y.bot:=(resize_word _ _ (by rwa [bot])).trans bot
  have er:=resize_word q r ir
  have eqn:=fromNat_val q x.top nt;have eqd:=fromNat_val q x.bot dt;have eqc:=fromNat_val q C cr
  obtain ⟨n,d,bill⟩:=scale_fields (fromNat q x.top) (fromNat q x.bot) (resizeWord q a) (resizeWord q b)
     (resizeWord q r) (fromNat q C) (by rwa [er]) (by rwa [eqc]) (by rwa [eqn,eb,er]) (by rwa [eqd,ea,eqc])
  exact ⟨Prod.ext (word_value_injective q (by rw [fromNat_val _ _ num];exact n.trans (by rw [eqn,eb,er])))
    (word_value_injective q (by rw [fromNat_val _ _ den];exact d.trans (by rw [eqd,ea,eqc]))),bill⟩

/-- Generate the actual two scale registers appearing in installedMachine,
from its fixed literals and one geometric-table read. All widths and
costs in the conclusion are explicit in the public score precision. -/
theorem compiled_scale {O I W} {τ : ℚ} (p : ProgramRecipe O I W τ) {s M}
    (H Λ c : ℕ) (data : GeometryData p.spec s M) (stages:∀j,(p.spec j).stages≤H*Λ)
    (pos:0<Λ) (j : Fin p.K) (i : ℕ) (cp:0<(installedKernel p j i).common)
    (fit:(installedKernel p j i).common≤2^c) :
    let slot:=startSlot (priceSlots W τ) j
    let g:=p.spec slot
    let q:=(2*(s+s*(H+1)*M+1)+c+1)*Λ
    let w:=(s+s*(H+1)*M+2)*Λ
    let x:=data.base slot;let y:=data.ratio slot
    let rate:=publicRate (fromNat w x.top) (fromNat w x.bot) (fromNat w y.top) (fromNat w y.bot)
      (g.stages-i) g.exponent
    let pack:=packScale q (data.numerator slot) rate.result.1.1 rate.result.1.2 rate.result.2 (installedKernel p j i).common
    pack.result=configuredScale p data q j i ∧
    rate.gates+pack.gates≤2*((H*Λ+M)*(w*(10*(w+w))))+
      (w*(6*(w+1))+6*w+9*(w+1)+(w+2)*(6*(w+2)))+4*(q*(10*(q+q))) := by
  intro slot g q w x y rate pack
  let Y:=x.powProd y (g.stages-i) g.exponent
  let C:=(installedKernel p j i).common
  let X:=data.numerator slot
  obtain ⟨atop,abot,aval,cost⟩:=scheduled_stage p.spec s M H Λ data stages pos slot i
  change val rate.result.1.1=Y.top at atop;change val rate.result.1.2=Y.bot at abot
  change val rate.result.2=g.inverseRate i at aval
  have rp:0<g.inverseRate i:=by unfold Geometry.inverseRate Concentration.dyadicCutoff;positivity
  obtain ⟨_,n,d,_⟩:=stage_scale p.spec s M H Λ c data stages pos slot i C cp fit
  change X.top*Y.bot*g.inverseRate i<2^q at n;change X.bot*Y.top*C<2^q at d
  obtain ⟨words,fee⟩:=pack_scale q X Y rate.result.1.1 rate.result.1.2 rate.result.2 C atop abot
    (by rwa [aval]) cp (by rwa [aval]) d
  refine ⟨?_,Nat.add_le_add cost fee⟩
  change pack.result=(fromNat q (X.top*Y.bot*g.inverseRate i),fromNat q (X.bot*Y.top*C))
  rwa [aval] at words

end MatchingPTAS.Resources.Serial
