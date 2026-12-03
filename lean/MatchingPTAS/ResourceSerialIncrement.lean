import MatchingPTAS.ResourceSerialScaleCompile
import MatchingPTAS.ResourceSerialPrefixRate

namespace MatchingPTAS.Resources.Serial

def stageFields {k} (gs : Fin k→Geometry) {s M} (H Λ : ℕ) (d : GeometryData gs s M) (j : Fin k) (i : ℕ) :=
  let w:=(s+s*(H+1)*M+2)*Λ
  let g:=gs j;let x:=d.base j;let y:=d.ratio j
  publicRate (fromNat w x.top) (fromNat w x.bot) (fromNat w y.top) (fromNat w y.bot)
    (g.stages-i) g.exponent

def computedIncrement {k} (gs : Fin k→Geometry) {s M} (H Λ : ℕ) (d : GeometryData gs s M)
    (j : Fin k) (i : ℕ) :=
  let fields:=stageFields gs H Λ d j i
  let q:=(2*(s+s*(H+1)*M+1)+1)*Λ
  let unit:=fromNat q 1
  let inc:=packScale q (d.numerator j) fields.result.1.1 fields.result.1.2 unit 1
  WithGates.mk inc.result (fields.gates+inc.gates)

theorem computed_increment {k} (gs : Fin k→Geometry) {s M} (H Λ : ℕ) (d : GeometryData gs s M)
    (st:∀j,(gs j).stages≤H*Λ) (p:0<Λ) (j:Fin k) (i:ℕ) :
    let w:=(s+s*(H+1)*M+2)*Λ
    let q:=(2*(s+s*(H+1)*M+1)+1)*Λ
    let run:=computedIncrement gs H Λ d j i
    ratioWord run.result=(gs j).size i ∧ 0<val run.result.2 ∧
    run.gates≤2*((H*Λ+M)*(w*(10*(w+w))))+(w*(6*(w+1))+6*w+9*(w+1)+(w+2)*(6*(w+2)))+4*(q*(10*(q+q))) := by
  intro w q run
  let g:=gs j;let x:=d.base j;let y:=d.ratio j;let amount:=d.numerator j
  let Y:=x.powProd y (g.stages-i) g.exponent
  let raw:=stageFields gs H Λ d j i
  let unit:=fromNat q 1
  have oq:0<q:=by dsimp[q];positivity
  have valOne:val unit=1:=fromNat_val _ _ (Nat.one_lt_pow oq.ne' (by decide))
  obtain ⟨top,bot,_,cost⟩:=scheduled_stage gs s M H Λ d st p j i
  change val raw.result.1.1=Y.top at top;change val raw.result.1.2=Y.bot at bot
  have rp:0<g.inverseRate i:=by unfold Geometry.inverseRate Concentration.dyadicCutoff;positivity
  obtain ⟨_,n,b,_⟩:=stage_scale gs s M H Λ 0 d st p j i 1 (by decide) (by decide)
  change amount.top*Y.bot*g.inverseRate i<2^q at n
  change amount.bot*Y.top*1<2^q at b
  have nt:amount.top*Y.bot<2^q:=(Nat.le_mul_of_pos_right _ rp).trans_lt n
  have dt:amount.bot*Y.top<2^q:=by simpa using b
  obtain ⟨eq,pack⟩:=pack_scale q amount Y raw.result.1.1 raw.result.1.2 unit 1 top bot (by rw [valOne];decide) (by decide)
    (by rw [valOne,Nat.mul_one];exact nt) b
  have same: run.result=(fromNat q (amount.top*Y.bot),fromNat q (amount.bot*Y.top)):=by
    change (packScale q amount raw.result.1.1 raw.result.1.2 unit 1).result=_
    simpa only [valOne,Nat.mul_one] using eq
  have scores:=geometry_registers g x y amount s (d.baseEq j) (d.ratioEq j) (d.numeratorEq j)
    (d.orderPos j) (d.baseSize j) (d.ratioSize j) (d.numeratorSize j) i
  exact ⟨by rw [same];unfold ratioWord;rw [fromNat_val _ _ nt,fromNat_val _ _ dt];exact scores.1.symm,
    by rw [same,fromNat_val _ _ dt];exact Nat.mul_pos amount.positiveBot Y.positiveTop,Nat.add_le_add cost pack⟩

end MatchingPTAS.Resources.Serial
