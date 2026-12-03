import MatchingPTAS.ResourceSerialPublicStage
import MatchingPTAS.ResourceSerialDegreeCut
import MatchingPTAS.ResourceSerialLoopRegister

namespace MatchingPTAS.Resources.Serial

def compiledCut {k out} (gs : Fin k→Geometry) {s M} (H Λ : ℕ) (d : GeometryData gs s M)
    (one : Word out) (j : Fin k) (i : ℕ) :=
  let w:=(s+s*(H+1)*M+2)*Λ
  let g:=gs j
  let x:=d.base j
  let y:=d.ratio j
  let load:=publicRate (fromNat w x.top) (fromNat w x.bot) (fromNat w y.top) (fromNat w y.bot)
    (g.stages-i) g.exponent
  let gate:=degreeCut out one load.result.1.1 load.result.1.2 load.result.2
  WithGates.mk gate.result (load.gates+gate.gates)

/-- The abstractly specified close-stage word is unique. It is physically
constructed on request from logarithmic-size geometric literals and the
same global integer grid used by the stores. -/
theorem compiled_cut {k out} (gs : Fin k→Geometry) {s M} (H Λ : ℕ) (data : GeometryData gs s M)
    (stage:∀j,(gs j).stages≤H*Λ) (pos:0<Λ) (one : Word out) (j : Fin k) (i : ℕ) (known : Word out)
    (old : (val known:ℤ)=⌊(val one:ℚ)*(gs j).limit i⌋) :
    let w:=(s+s*(H+1)*M+2)*Λ
    let job:=compiledCut gs H Λ data one j i
    job.result=known ∧
    job.gates≤2*((H*Λ+M)*(w*(10*(w+w))))+(w*(6*(w+1))+6*w+9*(w+1)+(w+2)*(6*(w+2)))+
      (out*(10*(w+out))+(w+2)*(10*(w+(w+2)))+(w+out)*(6*(w+(w+2)+1+1))) := by
  intro w job
  let g:=gs j
  let x:=data.base j;let y:=data.ratio j
  let raw:=x.powProd y (g.stages-i) g.exponent
  let run:=publicRate (fromNat w x.top) (fromNat w x.bot) (fromNat w y.top) (fromNat w y.bot) (g.stages-i) g.exponent
  obtain ⟨top,bot,rate,fc⟩:=scheduled_stage gs s M H Λ data stage pos j i
  change val run.result.1.1=raw.top at top;change val run.result.1.2=raw.bot at bot
  change val run.result.2=g.inverseRate i at rate;change run.gates≤_ at fc
  have degree : g.degree i=raw.val:=by rw [Geometry.degree,data.baseEq j,data.ratioEq j,ratio_geom_value]
  have positive:0<val run.result.2:=by rw [rate];unfold Geometry.inverseRate Concentration.dyadicCutoff;positivity
  have limit:g.limit i=(1/(val run.result.2:ℚ))*((val run.result.1.1:ℚ)/(val run.result.1.2:ℚ))/2:=by
    rw [Geometry.limit,Geometry.fraction,degree,top,bot,rate];rfl
  obtain ⟨eq,fee⟩:=degree_cut out one run.result.1.1 run.result.1.2 run.result.2 (bot.symm ▸ raw.positiveBot)
     positive (g.limit i) limit (by rw [←old];exact val_lt known)
  have same: val (degreeCut out one run.result.1.1 run.result.1.2 run.result.2).result=val known :=
    Int.ofNat_inj.mp (eq.trans old.symm)
  exact ⟨word_value_injective _ same,Nat.add_le_add fc fee⟩

end MatchingPTAS.Resources.Serial
