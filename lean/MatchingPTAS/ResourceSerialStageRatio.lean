import MatchingPTAS.ResourceSerialScoreWidth
import MatchingPTAS.ResourceSerialInstalledGrid

namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {k : ℕ}

/-- The stage scale is the public size increment times the inverse rate
divided by the kernel denominator. Neither input rows nor future quotas
enter its representation. -/
def stageScale (g : Geometry) (base ratio amount : PositiveRatio) (C i : ℕ) :
    ℕ×ℕ :=
  let inc:=amount.quot (base.powProd ratio (g.stages-i) g.exponent)
  (inc.top*g.inverseRate i,inc.bot*C)

theorem stage_scale (gs : Fin k→Geometry) (s M H Λ c : ℕ) (data : GeometryData gs s M)
    (stages : ∀j,(gs j).stages≤H*Λ) (pΛ:0<Λ) (j : Fin k) (i C : ℕ) (pc : 0<C) (small:C≤2^c) :
    let g:=gs j
    let q:=(2*(s+s*(H+1)*M+1)+c+1)*Λ
    let scale:=stageScale g (data.base j) (data.ratio j) (data.numerator j) C i
    0<scale.2 ∧ scale.1<2^q ∧ scale.2<2^q ∧ (g.size i/(C:ℚ)/g.fraction i)=(scale.1:ℚ)/(scale.2:ℚ) := by
  intro g q scale
  let inc:=(data.numerator j).quot ((data.base j).powProd (data.ratio j) (g.stages-i) g.exponent)
  obtain ⟨value,fit,positive,rate⟩:=geometry_registers g (data.base j) (data.ratio j) (data.numerator j) s
    (data.baseEq j) (data.ratioEq j) (data.numeratorEq j) (data.orderPos j)
    (data.baseSize j) (data.ratioSize j) (data.numeratorSize j) i
  let L:=s*(g.stages+1)*g.exponent
  let G:=(s+s*(H+1)*M+1)*Λ
  have st:g.stages+1≤(H+1)*Λ:=by nlinarith [stages j]
  have incWidth : s+L≤G:=by
    have prod:=Nat.mul_le_mul (Nat.mul_le_mul_left s st) (data.orderSize j)
    dsimp [G,L];nlinarith only [prod,Nat.mul_le_mul_left s pΛ]
  have rWidth:L+1≤G:=by
    have prod:=Nat.mul_le_mul (Nat.mul_le_mul_left s st) (data.orderSize j)
    dsimp [G,L];nlinarith only [prod,pΛ]
  have a : inc.top≤2^G:=fit.1.trans (Nat.pow_le_pow_right (by decide) incWidth)
  have b : inc.bot≤2^G:=fit.2.trans (Nat.pow_le_pow_right (by decide) incWidth)
  have d : g.inverseRate i≤2^G:=rate.trans (Nat.pow_le_pow_right (by decide) rWidth)
  have both : G+G<q:=by dsimp [q,G];nlinarith only [pΛ,Nat.zero_le (c*Λ)]
  have co : G+c<q:=by dsimp [q,G];nlinarith only [pΛ,Nat.mul_le_mul_left c pΛ,Nat.zero_le (s*(H+1)*M*Λ)]
  refine ⟨Nat.mul_pos inc.positiveBot pc,?_,?_,?_⟩
  · apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide : 1<2) both)
    rw [pow_add];exact Nat.mul_le_mul a d
  · apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide : 1<2) co)
    rw [pow_add];exact Nat.mul_le_mul b small
  · change _=((inc.top*g.inverseRate i:ℕ):ℚ)/((inc.bot*C:ℕ):ℚ)
    rw [value];change inc.val/(C:ℚ)/(1/(g.inverseRate i:ℚ))=_
    simp only [PositiveRatio.val,Nat.cast_mul,div_div_eq_mul_div,one_div,div_inv_eq_mul]
    ring

end MatchingPTAS.Resources.Serial
