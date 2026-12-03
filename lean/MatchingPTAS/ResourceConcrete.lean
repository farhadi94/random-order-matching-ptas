import MatchingPTAS.ResourceFinalBounds
import MatchingPTAS.ResourceDeadline
import MatchingPTAS.ResourcePriceCallback
import MatchingPTAS.ResourcePublicColors

/-! # Hard resources for the supplied-price, known-horizon controller

The public ordinary binomial scheduling, all replay, frozen votes,
independent public colors and returned matching are included. -/
namespace MatchingPTAS.Resources
variable {n k cap b B : ℕ}

def retryExponent (k A H C b Λ : ℕ) :=
  let P:=k*(4*H+2)
  (C+3+((P+1)*(k*(A+1))+b+P))*Λ

theorem fair_color_width (b n w : ℕ) (pw : 0<w) : (publicColors b n).widthBound w := by
  simp only [publicColors,CoinPlan.width_lift_iff]
  apply step_width
  intro _ _
  exact fits_recip 2 (by simpa using Nat.pow_le_pow_right (by decide : 0<2) pw)

theorem concrete_resources (xs : List (Record n)) (guardWidth : ℕ) (groups : List (Fin k))
    (code : CopyCode n k cap b) (g : Fin k→Geometry) (kern : Fin k→ScoreKernel)
    (recipes : Fin k→TestRecipe k b) (units : Record n→ℕ) (A C H Λ s M h : ℕ)
    (data : GeometryData g s M) (stages : ∀j,(g j).stages≤H*Λ) (slots : groups.length≤k)
    (hn : 0<n) (pΛ : 0<Λ) (ids : n≤2^Λ) (edges : xs.length<n^2+1)
    (limit : cap≤A*n*Λ^C) (numerical : guardWidth≤A*Λ^2)
    (event : Finset (Edge n)→Bool) :
    let m:=retryExponent k A H C b Λ
    let colors:=publicColors b n
    let root:=priceCallback (n:=n) (cap:=cap) recipes units
    let ss:=programRows g groups
    let actual:=geometricCopy xs.length guardWidth groups code g kern root colors.law
    let Reach:={u : actual.State // ∃ys : List (Record n), (∀r∈ys,recordBound B r) ∧ u∈(actual.read actual.start ys).support}
    let tree:=physicalTree (configuredCode code g kern root) (frameGuard guardWidth) colors ss xs
    let T:=treeBudget xs.length ss.length k cap (b*n)
    let J:=k*(4*H+2)+3
    (∃bits : ℕ, bits≤(40*(k+b+1)*(A+1)+3*(J+1)^2)*n*Λ^(C+2+2)*(B+Λ) ∧ Nonempty (Reach ↪ Fin (2^bits))) ∧
    tree.worstBits (m+h)≤T*((m+h)*geometricWord s M H Λ) ∧
      ((((actual.read actual.start xs).bind actual.finish).map event) true).toReal-(1/2:ℝ)^h ≤
        tree.cappedMean (m+h) (fun a=>if event a then 1 else 0) := by
  intro m colors root ss actual Reach tree T J
  let P:=k*(4*H+2)
  have size:=scheduled_bound groups (fun j=>(g j).stages) (fun j=>(g j).initial) (fun j=>(g j).inverseRate)
    (H*Λ) (fun j _=>stages j)
  have len : ss.length≤P*Λ := by
    have x:=Nat.mul_le_mul_right (4*(H*Λ)+2) slots
    have p : 4*(H*Λ)+2≤(4*H+2)*Λ := by nlinarith
    exact (size.trans x).trans ((Nat.mul_le_mul_left k p).trans_eq (by dsimp [P];ring))
  have req : T≤2^m := request_logarithm xs.length ss.length n k cap (b*n) A P C b Λ pΛ ids
    (by omega) len limit le_rfl
  have wid : 0<geometricWord s M H Λ := by unfold geometricWord;positivity
  exact scheduled_resources xs guardWidth groups code g kern root colors A C H Λ s M h m data
    stages slots hn pΛ ids edges limit numerical (fair_color_width b n _ wid) req event

end MatchingPTAS.Resources
