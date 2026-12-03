import MatchingPTAS.CausalRoundTuning
import MatchingPTAS.CausalProgramExecution
import MatchingPTAS.AcquisitionGeometry
import MatchingPTAS.SamplingCallbackNeighborhood
import MatchingPTAS.ResourceKernelCertificate

/-! A single indexed program from the chronological parameter choices.
The number of vertices determines only the number of geometric stages.
The coefficient tables and their support bounds are fixed in advance. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Acquisition PriceRound OuterCut

structure TuningInput (W : ℕ) (τ : ℚ) where
  ε : ℝ
  positive : 0<ε
  weight : 0<W
  grid : 0<(τ:ℝ)
  time : ℝ
  duration : 0<time
  priceTime : ℕ→ℕ
  tolerance : ℝ→ℝ
  tolPos : ∀C,0≤C→0<tolerance C
  decoder : ℕ

namespace TuningInput
variable {W : ℕ} {τ : ℚ} (t : TuningInput W τ)
def gain := (outerMenu t.ε t.positive W t.weight).gain
def outer := outerTuning t.ε t.positive W t.weight
def inner := innerTuning W t.weight (τ:ℝ) t.time t.grid t.duration t.priceTime t.tolerance t.tolPos

def outerFactor (I : ℕ) := outerFactors I (priceSlots W τ) (fun F=>t.outer F t.time t.duration) t.inner
def outerAt (I o : ℕ) := t.outer (t.outerFactor I o) t.time t.duration
def innerFactor (I o : ℕ) := innerFactors (priceSlots W τ) (t.inner (t.outerAt I o)) (t.outerFactor I o)
def innerAt (I o i : ℕ) := t.inner (t.outerAt I o) (t.innerFactor I o i)

theorem next_inner (I o i : ℕ) : t.innerFactor I o (i+1)=t.innerFactor I o i+(priceSlots W τ)*(t.innerAt I o i).archive := rfl
theorem next_outer (I o : ℕ) : t.outerFactor I (o+1)=t.innerFactor I o I := rfl

end TuningInput

def InnerTuning.scoreKernel (t : InnerTuning) (den : Polynomial ℚ→ℕ→ℕ) : ScoreKernel :=
  let a:=t.design.par
  let K:=(1+2*t.degree)^t.radius*t.degree
  { radius:=t.radius+2, support:=a.support, inner:=K, common:=den a.polynomial K
    a:=1, d:=1, candidate:=1, increment:=1, polynomialValues:=Vector.ofFn (fun j=>a.polynomial.eval (j.val:ℚ)) }

def scoreDen (P : Polynomial ℚ) (K : ℕ) := (kernel_certificate P K).choose

theorem scoreDen_valid (P : Polynomial ℚ) (K : ℕ) :
    0<scoreDen P K ∧ ExactKernel P K (scoreDen P K) ∧ ∃A,BoundedKernel P K (scoreDen P K) A := by
  have h:=(kernel_certificate P K).choose_spec.choose_spec
  exact ⟨h.1,h.2.1,_,h.2.2⟩

namespace TuningInput
variable {W : ℕ} {τ : ℚ} (t : TuningInput W τ)
def program (I n : ℕ) (den : Polynomial ℚ→ℕ→ℕ) : ProgramRecipe (outerRounds t.gain) I W τ where
  nonempty:=Nat.succ_pos _
  oldDegree:=fun o=>(t.outerAt I o).degree
  seedTime:=fun o=>(t.outerAt I o).seedTime
  seedLimit:=fun o=>(t.outerAt I o).seedLimit
  newDegree:=fun o a=>(t.innerAt I o (a.val-1)).degree
  priceTime:=t.priceTime
  geometry:=fun o a=>if a.val=0 then ⟨0,1,2,2,1,(t.outerAt I o).rate⟩ else
    let g:=t.innerAt I o (a.val-1);g.design.physicalGeometry n g.rate
  kernel:=fun o a _=>(t.innerAt I o (a.val-1)).scoreKernel den
  decoderRadius:=t.decoder

theorem inner_geometry (I n : ℕ) (den) (o : Fin (outerRounds t.gain)) (i : Fin I) :
    (t.program I n den).geometry o i.succ=(t.innerAt I o i).design.physicalGeometry n (t.innerAt I o i).rate := by
  simp [program,Fin.val_succ]

theorem price_radius (I n : ℕ) (den) (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) :
    let a:=t.program I n den
    acquisitionRadius (a.recipes (assigned o i.val I (priceID p)))=(t.innerAt I o i).radius := by
  intro a
  rw [ProgramRecipe.assigned_eq]
  simp only [ProgramRecipe.recipes,ProgramRecipe.baseTest,coords_slot,
    acquisitionRadius,callbackRadius,installGrid,ProgramRecipe.bits,List.length_map,List.length_finRange]
  change t.priceTime (t.innerAt I o (i.succ.val-1)).degree+1+(t.outerAt I o).seedTime*((t.outerAt I o).seedLimit+1)+2+2=(t.innerAt I o i).radius
  rw [Fin.val_succ,Nat.add_sub_cancel]
  rfl

end TuningInput
end MatchingPTAS.CausalCall
