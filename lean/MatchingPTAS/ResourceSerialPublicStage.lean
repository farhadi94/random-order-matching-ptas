import MatchingPTAS.ResourceSerialGeometryTable
import MatchingPTAS.ResourceSerialStageRatio

namespace MatchingPTAS.Resources.Serial

/-- The stage table's degree and dyadic sampling rate are generated from
constant base/ratio words in logarithmic width and cubic gate time. -/
theorem scheduled_stage {k} (gs : Fin k→Geometry) (s M H Λ : ℕ) (data : GeometryData gs s M)
    (stages:∀j,(gs j).stages≤H*Λ) (pΛ:0<Λ) (j : Fin k) (i : ℕ) :
    let g:=gs j
    let x:=data.base j;let y:=data.ratio j
    let w:=(s+s*(H+1)*M+2)*Λ
    let power:=g.stages-i
    let v:=x.powProd y power g.exponent
    let job:=publicRate (fromNat w x.top) (fromNat w x.bot) (fromNat w y.top) (fromNat w y.bot) power g.exponent
    val job.result.1.1=v.top ∧ val job.result.1.2=v.bot ∧ val job.result.2=g.inverseRate i ∧
      job.gates≤2*((H*Λ+M)*(w*(10*(w+w))))+(w*(6*(w+1))+6*w+9*(w+1)+(w+2)*(6*(w+2))) := by
  intro g x y w power v job
  have hs:g.stages+1≤(H+1)*Λ:=by nlinarith [stages j]
  have bounds:=ratio_geom_width x y power g.exponent s (data.baseSize j) (data.ratioSize j)
  have exponent:s*(power+1)*g.exponent<w:=by
    have p:power+1≤(H+1)*Λ:=(Nat.add_le_add_right (Nat.sub_le ..) _).trans hs
    have mul:=Nat.mul_le_mul (Nat.mul_le_mul_left s p) (data.orderSize j)
    dsimp [w];nlinarith only [mul,pΛ,Nat.zero_le (s*Λ)]
  have xs:s<w:=by
    dsimp [w];nlinarith only [pΛ,Nat.mul_le_mul_left s pΛ,Nat.zero_le (s*(H+1)*M*Λ)]
  have output:=Nat.pow_lt_pow_right (by decide : 1<2) exponent
  have inp:=Nat.pow_lt_pow_right (by decide : 1<2) xs
  obtain ⟨a,b,c,work⟩:=public_rate g x y w i (data.baseEq j) (data.ratioEq j) (data.orderPos j)
    ⟨(data.baseSize j).1.trans_lt inp,(data.baseSize j).2.trans_lt inp,
     (data.ratioSize j).1.trans_lt inp,(data.ratioSize j).2.trans_lt inp⟩
    ⟨bounds.1.trans_lt output,bounds.2.trans_lt output⟩
  exact ⟨a,b,c,work.trans (by gcongr;exact (Nat.sub_le ..).trans (stages j);exact data.orderSize j)⟩

end MatchingPTAS.Resources.Serial
