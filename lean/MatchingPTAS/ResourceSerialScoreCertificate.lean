import MatchingPTAS.ResourceSerialAllocatedChild
import MatchingPTAS.ResourceSerialScoreEnvelope
import MatchingPTAS.ResourceSerialMachineLayout
import MatchingPTAS.ResourceSerialAddressedScore
import MatchingPTAS.ResourceSerialPhysicalScore

namespace MatchingPTAS.Resources.Serial
open CausalCall QFormula
variable {n O I W v capacity out : ℕ} {τ : ℚ} {a : ProgramRecipe O I W τ}

structure ScoreCertificate (m : RegisterMachine a n capacity out v) (bound : ℕ) where
  B : ℕ
  u : ℕ
  literal : ℕ
  index : ℕ
  coefficient : ℕ
  scaleBits : ℕ
  scale : Fin a.K→ℕ→Word scaleBits×Word scaleBits
  selection : m.score=physicalScore m.ids a B u index coefficient literal m.one scale
  parameters : ∃s M Ch c,∃data : GeometryData a.spec s M,
    scale=configuredScale a data scaleBits ∧ scaleBits=(2*(s+s*(Ch+1)*M+1)+c+1)*v ∧
    (∀j,(a.spec j).stages≤Ch*v) ∧
    ∀j i,0<(installedKernel a j i).common ∧ (installedKernel a j i).common≤2^c
  grid : val m.one=(gridFactors a.spec (fun j=>a.kernel (coords j).1 (coords j).2.1 (coords j).2.2)
    (a.code (n:=n) (cap:=capacity) inputUnits).group).prod
  stages : ∀j,(a.spec j).stages≤m.S
  room : ∃A, val m.one≤A ∧ A<2^m.guardWidth ∧ n^2*A<2^m.guardWidth ∧ m.S<2^m.guardWidth ∧ n^2*A+A<2^out
  menu : ∃fee,Nonempty (WidthMenu a n capacity v B u index coefficient literal fee)
  scratch : ∀j i,
    let D:=(installedKernel a j i).support
    let H:=originalCallbackSpace (a.recipes j) n capacity v B D u index
    originalScoreRoom (a.recipes j) D u literal n capacity v index coefficient scaleBits out B+
      (positionGates capacity D literal H coefficient D+lookupBudget D v+(capacity+1)*(2*B+1))+
      publicReadBill (scoreHeight a j) scaleBits coefficient+templatePositionCost D v literal≤bound

/-- The public integer constants and geometric tables fixed before the
vertex count, confidence request, horizon, and retry budget. -/
structure ScoreLayout (t : TuningInput W τ) (I : ℕ) where
  B : ℕ
  u : ℕ
  literal : ℕ
  base : ℕ
  order : ℕ
  height : ℕ
  common : ℕ
  stages : ℕ
  routes : ℕ
  rateWidth : ℕ
  index : ℕ
  coefficient : ℕ
  grid : ℕ
  round : ℕ
  data : GeometryData (t.program I 0 scoreDen).spec base order

def ScoreLayout.scaleWidth {t : TuningInput W τ} (p : ScoreLayout t I) :=
  2*(p.base+p.base*(p.height+1)*p.order+1)+p.common+1

structure ScoreLayout.Installed {t : TuningInput W τ} (p : ScoreLayout t I)
    {m : RegisterMachine (t.program I n scoreDen) n capacity out v} {bound}
    (engine : ScoreCertificate m bound) : Prop where
  dataWidth : m.B=p.B
  routes : m.C=p.routes
  stages : m.S=p.stages*v
  rateWidth : m.rateWidth=p.rateWidth*v^2
  registerWidth : out=p.grid*v^2+2+p.round*v
  input : engine.B=p.B
  support : engine.u=p.u
  literal : engine.literal=p.literal
  address : engine.index=p.index+v+1
  bits : engine.coefficient=p.coefficient*(v+1)
  scaleWidth : engine.scaleBits=p.scaleWidth*v
  stageCount : ∀j,((t.program I n scoreDen).spec j).stages≤p.height*v
  commonBound : ∀j i, 0<(installedKernel (t.program I n scoreDen) j i).common ∧
    (installedKernel (t.program I n scoreDen) j i).common≤2^p.common
  sameScale : HEq engine.scale (configuredScale (t.program I n scoreDen)
    (literalGeometry t I n scoreDen p.data) (p.scaleWidth*v))

end MatchingPTAS.Resources.Serial
