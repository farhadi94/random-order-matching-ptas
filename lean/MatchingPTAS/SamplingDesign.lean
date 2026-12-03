import MatchingPTAS.SamplingLabeledAcquisition
import MatchingPTAS.SamplingOriginalCandidates
import MatchingPTAS.SamplingInitialMultiplier
import MatchingPTAS.SamplingCertifiedTape
import MatchingPTAS.TrainingJointLaw
import MatchingPTAS.TrainingPrefixSchedule
import MatchingPTAS.SamplingCover
import MatchingPTAS.WeightAssembly

/-! # Parameters and the physical run of a large-rank acquisition -/
noncomputable section
namespace MatchingPTAS.Acquisition
open Finset LoadTransfer SamplingDriver Concentration EndpointSample LocalPatterns
open scoped NNReal Classical

structure Design where
  par : ScoreParameters
  A : ℚ
  B : ℚ
  rho : ℚ
  k : ℕ

namespace Design
variable (g : Design)
def ratio := g.rho^g.par.exponent
def top (n : ℕ) := initialTop n g.A (g.ratio-1)
def stages (n : ℕ) := g.k*(1+Nat.log 2 (g.top n))
def degree (n : ℕ) := horizonDegree g.par.exponent (g.stages n+1) g.B g.rho
def level (n i : ℕ) := degreeBound (g.degree n i)
def size (n : ℕ) := physicalSize g.A (g.degree n 0) g.ratio
def rate := 2*(g.A:ℝ)/(1-1/(g.ratio:ℝ))
def ceiling := (⌈g.B^g.par.exponent⌉₊:ℝ)
def intensity (U : ℝ) := 3*(2+U)+2+U*g.rate+g.rate+2*g.ceiling+1
def archiveFactor (U : ℝ) := ⌈2*(g.intensity U+1)⌉₊
def test {n m u v : ℕ} (e : Labels n m u v) (R d : ℕ) (G : Finset (Edge n)) (r : ℕ)
    (z : Fin u→Bool) (rule : Fin n→Finset (Edge n)→ℚ) :=
  scoreTest g.par R d 1 r g.A (e.H z) G rule e.code (g.level n) (g.size n) (g.degree n)
def data {n m u v : ℕ} (e : Labels n m u v) (R d : ℕ) (G : Finset (Edge n)) (r : ℕ)
    (y : Fin v→Bool) (z : Fin u→Bool) (rule : Fin n→Finset (Edge n)→ℚ) (t : (g.test e R d G r z rule).Tape (g.stages n) 0) :=
  tapeData (g.test e R d G r z rule) (g.stages n) t (e.unread y)

theorem geometry (n : ℕ) (hB : 1≤g.B) (hρ : 1<g.rho) (hM : 0<g.par.exponent) :
    (∀ i,1≤g.degree n i) ∧
    (∀ i<g.stages n,g.degree n i=g.ratio*g.degree n (i+1)) ∧
    g.degree n (g.stages n)=g.B^g.par.exponent ∧
    (∀ i,0<g.level n i) ∧ (∀ i,((g.level n i/2:ℕ):ℝ)=(⌈g.degree n i⌉₊:ℝ)) := by
  have hd (i : ℕ) : 1≤g.degree n i := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hρ.le))
  refine ⟨hd,?_,?_,?_,?_⟩
  · intro i hi
    unfold degree horizonDegree ratio
    rw [show g.stages n+1-1-i = (g.stages n+1-1-(i+1))+1 by omega,pow_succ,←mul_pow]
    congr 1; ring
  · simp [degree,horizonDegree]
  · intro i
    have p : (0:ℚ)<(⌈g.degree n i⌉₊:ℚ) := (zero_lt_one.trans_le (hd i)).trans_le (Nat.le_ceil _)
    have h : 0<⌈g.degree n i⌉₊ := by exact_mod_cast p
    unfold level degreeBound;omega
  · intro i;simp [level,degreeBound]

def numerical (g : Design) (κ : ℚ) : Prop := ∀ n : ℕ, ∀ r : ℝ, 0≤r →
    let S := g.stages n
    let D := g.degree n
    let K := g.level n
    let a i := (g.A:ℝ)/(D i:ℝ)
    let c i := (⌈D i⌉₊:ℝ)
    let tol i := a i*((K i:ℝ)/((g.A:ℝ)*dyadicCutoff g.par.exponent (K i)))
    let cost i := g.par.outlierBound*r/(K i:ℝ)^1
    let tail i := r/(K i:ℝ)^(2*1)
    let low i := r/(K i:ℝ)^1
    prefixLoad tol S≤(κ:ℝ) ∧
    (∑ i∈range S,cost i*(1+3+tailAllowance a c S i))+(∑ i∈range S,a i*tail i)≤(κ:ℝ)*r/2 ∧
    (∑ i∈range S,low i)≤(κ:ℝ)*r/2 ∧ prefixLoad a S≤1 ∧
    (∑ i∈range (S+1),tail i)≤(κ:ℝ)*r/2 ∧
    (∑ i∈range (S+1),1/(dyadicCutoff g.par.exponent (K i):ℝ))≤(κ:ℝ)/384

def trainLaw (g : Design) (R d : ℕ) (p : ℝ≥0) (hp : p≤1) (F : ℝ) (κ : ℚ) (b : ℝ) (s : ℕ) : Prop :=
  ∀ {n m u v ℓ : ℕ} (e : Labels n m u v) (G P : Finset (Edge n)) (_ : Feasible G P)
    (_ : ∀ Q,Feasible G Q→Q.card≤P.card) (_ : e.J⊆G) (_ : 0<ℓ) (_ : (u:ℝ)≤F*P.card) (_ : b*(1+ℓ)^s≤P.card)
    (rule : (Fin u→Bool)→Fin n→Finset (Edge n)→ℚ) (_ : ∀ z w Q,rule z w Q=0 ∨ rule z w Q=1)
    (_ : ∀ z w,rule z w ∅=1) (y : Fin v→Bool),
    let X := fun z=>g.test e R d G P.card z (rule z)
    let S := g.stages n
    productMean (fun _=>sampleCoin p hp) (fun z=>if g.par.ready R d 1 ℓ P.card ((κ:ℝ)/3) e.marker z (rule z) then
      (X z).tapeMean S 0 (fun t=>if (X z).deviates S 0 ⟨initial n,e.unread y⟩ t then 1 else 0) else 1) ≤
      (3+5*n)*Real.exp (-(ℓ:ℝ))+S*((1+2*n)*Real.exp (-(ℓ:ℝ))+2*(1+n)*Real.exp (-(ℓ:ℝ)))

end Design

/-- All constants and the fixed-rank gate are chosen before the graph and the
number of vertices. -/
theorem choose_design (R d : ℕ) (p : ℝ≥0) (hp : 0<p) (hp' : p≤1) (F : ℝ) (hF : 0<F) (κ : ℚ) (hk : 0<κ) :
    ∃ (g : Design) (b : ℝ) (s : ℕ), 0<b ∧ 0<g.A ∧ 2≤g.B ∧ 1<g.rho ∧
    1<g.ratio ∧ g.ratio≤1+1/16 ∧ 0<g.par.exponent ∧ 0<g.par.outlierBound ∧
    16+16*(2*F)/(κ:ℝ)≤g.A ∧ (∀ n,(g.top n:ℚ)≤g.degree n 0) ∧
    g.numerical κ ∧ g.trainLaw R d p hp' F κ b s := by
  have kr : (0:ℝ)<κ := by exact_mod_cast hk
  let A : ℚ := (⌈16+16*(2*F)/(κ:ℝ)⌉₊:ℕ)
  have Aok : 16+16*(2*F)/(κ:ℝ)≤A := by dsimp [A];push_cast;exact Nat.le_ceil _
  have ap : 0<A := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<16+16*(2*F)/(κ:ℝ)) Aok)
  obtain ⟨par,floor,b,s,hM,hH,hb,train⟩ := joint_training_schedule R d 1 p hp hp' ap
    (θ:=1/16) (by norm_num) (by norm_num) hF (show 0<(κ:ℝ)/3 by positivity)
  let ρ := 1+(1/16:ℚ)/2^par.exponent
  have rp : 1<ρ := by dsimp [ρ]; linarith [show (0:ℚ)<(1/16)/2^par.exponent by positivity]
  have hm : 0<par.exponent := by omega
  obtain ⟨B,lower,one,finite⟩ := finite_training_budgets par.exponent 1 ρ A par.outlierBound κ ((κ:ℝ)/384)
    (max 2 (floor:ℝ)) hm (by decide) rp ap hH.le kr (by positivity)
  have fe : (floor:ℚ)≤B := by exact_mod_cast (le_max_right (2:ℝ) (floor:ℝ)).trans lower
  have big : (2:ℚ)≤B := by exact_mod_cast (le_max_left (2:ℝ) (floor:ℝ)).trans lower
  obtain ⟨rho,k,eq,hrho,hpwr,hlim,start,law⟩ := train B big fe
  subst rho
  let g : Design := ⟨par,A,B,ρ,k⟩
  refine ⟨g,b,s,hb,ap,big,hrho,hpwr,hlim,hm,hH,Aok,fun n=>start (g.top n),?_,?_⟩
  · intro n r nn
    exact finite B le_rfl (g.stages n) r nn
  · intro n m u v ℓ e G P fp best sub hl sparse gate rule bin iso y
    have rates (i : ℕ) (_ : i<g.stages n) : 0<g.size n i := by
      have hd := (g.geometry n (by change (1:ℚ)≤B; linarith) rp hm).1 0
      exact mul_pos (div_pos ap (zero_lt_one.trans_le hd)) (pow_pos (zero_lt_one.trans hpwr) _)
    exact law (g.top n) (initialTop_bounds n _ _).1 G P fp best e.marker hl sparse gate (g.size n) rates e.code rule bin iso
      (fun _=>e.unread y) (fun _=>e.unread_simple y) (fun _=>(e.unread_sub y).trans sub) (fun z=>e.separate_unread y z)

end MatchingPTAS.Acquisition
