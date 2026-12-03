import MatchingPTAS.ResourceSerialInstalled
import MatchingPTAS.ResourceFinalBounds

namespace MatchingPTAS.Resources.Serial
open CausalCall

/-- Logarithmic score/cursor precision under a semistreaming archive cap.
This pays for all physical base-m tuple addresses and signed partial sums,
including all geometric stages in the schedule. -/
theorem score_word_bound (n cap A C Λ rate r D B : ℕ)
    (p : 0<Λ) (ids : n≤2^Λ) (limit : cap≤A*n*Λ^C) (rateFit : rate≤2^(r*Λ)) (coef : 0<B) :
    let width:=(A+3+C+r+B+1)*(D+1)*(Λ+1)
    cap<2^width ∧ rate<2^width ∧ (cap+1)^D*(B*rate^D)<2^width := by
  intro width
  have leΛ : Λ≤2^Λ:=(Nat.lt_two_pow_self).le
  have powC : Λ^C≤2^(Λ*C):=by rw [pow_mul];exact Nat.pow_le_pow_left leΛ _
  have coefA : A≤2^A:=(Nat.lt_two_pow_self).le
  have coefB : B≤2^B:=(Nat.lt_two_pow_self).le
  have bound : cap≤2^(A+Λ+Λ*C):=by
    apply limit.trans
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul coefA ids) powC
  let pC:=A+Λ+Λ*C+1
  have succ : cap+1≤2^pC:=by
    dsimp [pC];rw [pow_succ]
    have pos:0<2^(A+Λ+Λ*C):=by positivity
    omega
  have time : 1≤Λ+1:=by omega
  have big : pC*D+(B+r*Λ*D)<width:=by
    dsimp [pC,width];nlinarith [Nat.zero_le (A*D),Nat.zero_le (C*D),Nat.zero_le (r*D),
      Nat.zero_le ((A*D)*Λ),Nat.zero_le ((B*D)*Λ),Nat.zero_le (r*Λ),Nat.zero_le (A*Λ)]
  have capS : A+Λ+Λ*C<width:=by dsimp[width];nlinarith only [Nat.zero_le ((A+3+C+r+B+1)*D*(Λ+1)),Nat.zero_le (r*Λ),Nat.zero_le (B*Λ)]
  have rateS : r*Λ<width:=by dsimp[width];nlinarith only [Nat.zero_le ((A+3+C+r+B+1)*D*(Λ+1)),Nat.zero_le (A*Λ),Nat.zero_le (B*Λ),Nat.zero_le (C*Λ)]
  constructor
  · exact bound.trans_lt (Nat.pow_lt_pow_right (by decide) capS)
  constructor
  · exact rateFit.trans_lt (Nat.pow_lt_pow_right (by decide) rateS)
  · apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide : 1<2) big)
    rw [pow_add,pow_add,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left succ _) (Nat.mul_le_mul coefB (Nat.pow_le_pow_left rateFit _))

/-- Remove the per-stage power from every geometry-table access.
The exponent multiplying Λ depends only on the fixed menus. -/
theorem rate_exponent {k} (g : Fin k→Geometry) (s M H Λ : ℕ) (pΛ : 0<Λ)
    (geom : GeometryData g s M) (stages : ∀j,(g j).stages≤H*Λ) (j : Fin k) (i : ℕ) :
    1≤(g j).inverseRate i ∧ (g j).inverseRate i≤2^((s*(H+1)*M+1)*Λ) := by
  have facts:=geometry_registers (g j) (geom.base j) (geom.ratio j) (geom.numerator j) s
    (geom.baseEq j) (geom.ratioEq j) (geom.numeratorEq j) (geom.orderPos j)
    (geom.baseSize j) (geom.ratioSize j) (geom.numeratorSize j) i
  refine ⟨facts.2.2.1,facts.2.2.2.trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  have hs:(g j).stages+1≤(H+1)*Λ:=by nlinarith [stages j]
  have hz:=Nat.mul_le_mul (Nat.mul_le_mul_left s hs) (geom.orderSize j)
  nlinarith only [hz,pΛ]

end MatchingPTAS.Resources.Serial
