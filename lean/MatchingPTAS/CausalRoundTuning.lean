import MatchingPTAS.CausalBallTuning
import MatchingPTAS.CausalTrimTuning
import MatchingPTAS.CausalOuterLottery
import MatchingPTAS.SamplingSlotTransport

/-! Parameter choices in the order used by the proof. The preceding archive
size determines the next cutoff. Only then are the locality radius and the
next archive bound chosen. None of these constants involves the input graph. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources PriceRound Acquisition
open scoped NNReal Classical

structure Marker (F loss time : ℝ) extends TrimTuning where
  valid : toTrimTuning.ok F loss time

def marker {F loss time : ℝ} (hf : 0<F) (hl : 0<loss) (ht : 0<time) : Marker F loss time :=
  ⟨(choose_trim hf hl ht).choose,(choose_trim hf hl ht).choose_spec⟩

namespace Marker
variable {F loss time : ℝ} (a : Marker F loss time)
def prob : ℝ≥0 := ⟨(a.rate:ℝ),by exact_mod_cast a.valid.1.le⟩
theorem positive : 0<a.prob := by change (0:ℝ)<(a.rate:ℝ);exact_mod_cast a.valid.1
theorem atMostOne : a.prob≤1 := by change (a.rate:ℝ)≤1;exact_mod_cast a.valid.2.1
end Marker

structure OuterMenu (ε : ℝ) (W : ℕ) where
  gain : ℝ
  tail : ℝ
  positive : 0<gain
  tailPositive : 0<tail
  seedLimit : ℕ→ℕ
  seedTime : ℕ→ℕ
  seedTail : ℕ→ℝ

def outerMenu (ε : ℝ) (he : 0<ε) (W : ℕ) (hW : 0<W) : OuterMenu ε W :=
  let u:=conditioned_outer_risk ε he W hW
  let t:=u.choose_spec.choose_spec
  let seeds:=t.2.2
  ⟨u.choose,u.choose_spec.choose,t.1,t.2.1,fun d=>(seeds d).choose,
    fun d=>(seeds d).choose_spec.choose,fun d=>(seeds d).choose_spec.choose_spec.choose⟩

/-- The kernel bound uses exactly the seed lengths, number of independent
rounds and exponential rates selected by `outerMenu`. -/
def outerMenuRisk (ε : ℝ) (he : 0<ε) (W : ℕ) (hW : 0<W) (d : ℕ) :=
  ((conditioned_outer_risk ε he W hW).choose_spec.choose_spec.2.2 d).choose_spec.choose_spec.choose_spec

structure OuterTuning where
  rate : ℚ
  degree : ℕ
  seedLimit : ℕ
  seedTime : ℕ
  moment : ℝ
  momentPositive : 0<moment
  ballThreshold : ℝ
  ballPower : ℕ

def outerMark (ε : ℝ) (he : 0<ε) (W : ℕ) (hW : 0<W) (F : ℕ) (time : ℝ) (ht : 0<time) :=
  marker (F:=((F+1:ℕ):ℝ)) (loss:=(outerMenu ε he W hW).gain/(8*W))
    (by positivity) (div_pos (outerMenu ε he W hW).positive (by positivity)) ht

def outerTuning (ε : ℝ) (he : 0<ε) (W : ℕ) (hW : 0<W) (F : ℕ) (time : ℝ) (ht : 0<time) : OuterTuning :=
  let a:=outerMark ε he W hW F time ht
  let menu:=outerMenu ε he W hW
  let L:=menu.seedLimit a.degree
  let T:=menu.seedTime a.degree
  let mom:=outer_moment (T*(L+1)+1+2) a.prob a.positive a.atMostOne ((F+1:ℕ):ℝ) (by positivity)
  let h:=mom.choose_spec.choose_spec.choose_spec
  ⟨a.rate,a.degree,L,T,mom.choose,h.1,mom.choose_spec.choose,mom.choose_spec.choose_spec.choose⟩

theorem gain_choice (W : ℕ) (hW : 0<W) (τ time : ℝ) (hτ : 0<τ) (ht : 0<time) :
    ∃γ : ℚ,0<γ ∧ γ≤1/16 ∧ (γ:ℝ)≤time ∧ 3*(γ:ℝ)≤(1/33:ℝ)*gridFraction W τ/4 := by
  obtain ⟨g,_,pos,tiny,cal,_⟩:=choose_slot_rates W hW τ time hτ ht
  obtain ⟨x,zero,small⟩:=exists_rat_btwn (lt_min (show 0<(g:ℝ) by exact_mod_cast pos) ht)
  obtain ⟨a,b⟩:=lt_min_iff.mp small
  exact ⟨x,by exact_mod_cast zero,(show x≤g by exact_mod_cast a.le).trans tiny,b.le,by linarith only [a,cal]⟩

structure InnerTuning where
  rate : ℚ
  degree : ℕ
  radius : ℕ
  slack : ℚ
  design : Acquisition.Design
  threshold : ℝ
  power : ℕ
  archive : ℕ

def innerMark (outer : OuterTuning) (ξ : ℝ→ℝ) (pos : ∀C,0≤C→0<ξ C)
    (F : ℕ) (γ : ℚ) (hγ : 0<γ) (time : ℝ) (ht : 0<time) :=
  marker (F:=((F+1:ℕ):ℝ)) (loss:=ξ outer.moment) (time:=min time ((γ:ℝ)/16))
    (by positivity) (pos _ outer.momentPositive.le) (lt_min ht (by positivity))

def innerWitness (W : ℕ) (hW : 0<W) (τ time : ℝ) (hτ : 0<τ) (ht : 0<time)
    (T : ℕ→ℕ) (ξ : ℝ→ℝ) (pos : ∀C,0≤C→0<ξ C) (outer : OuterTuning) (F : ℕ) :=
  let gain:=gain_choice W hW τ time hτ ht
  let γ:=gain.choose
  let a:=innerMark outer ξ pos F γ gain.choose_spec.1 time ht
  let R:=T a.degree+1+outer.seedTime*(outer.seedLimit+1)+2+2
  confidence_acquisition R a.degree a.prob a.positive a.atMostOne ((F+1:ℕ):ℝ)
    (by positivity) γ gain.choose_spec.1 gain.choose_spec.2.1
    (a.valid.2.2.1.trans (min_le_right _ _))

def innerTuning (W : ℕ) (hW : 0<W) (τ time : ℝ) (hτ : 0<τ) (ht : 0<time)
    (T : ℕ→ℕ) (ξ : ℝ→ℝ) (pos : ∀C,0≤C→0<ξ C) (outer : OuterTuning) (F : ℕ) : InnerTuning :=
  let gain:=gain_choice W hW τ time hτ ht
  let γ:=gain.choose
  let a:=innerMark outer ξ pos F γ gain.choose_spec.1 time ht
  let R:=T a.degree+1+outer.seedTime*(outer.seedLimit+1)+2+2
  let choice:=innerWitness W hW τ time hτ ht T ξ pos outer F
  let g:=choice.choose
  ⟨a.rate,a.degree,R,γ,g,choice.choose_spec.choose,choice.choose_spec.choose_spec.choose,
    g.archiveFactor (2*((F+1:ℕ):ℝ))⟩

/-- `F` counts stored edges in multiples of the input matching number.
One group may open a separate archive for each of the `D` price tests. -/
def innerFactors (D : ℕ) (next : ℕ→InnerTuning) (start : ℕ) : ℕ→ℕ
  | 0=>start
  | i+1=>let F:=innerFactors D next start i; F+D*(next F).archive

def outerFactors (I D : ℕ) (outer : ℕ→OuterTuning) (inner : OuterTuning→ℕ→InnerTuning) : ℕ→ℕ
  | 0=>0
  | o+1=>let F:=outerFactors I D outer inner o
         innerFactors D (inner (outer F)) F I

end MatchingPTAS.CausalCall
