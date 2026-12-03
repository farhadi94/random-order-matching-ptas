import MatchingPTAS.CausalRichRisk
import MatchingPTAS.CausalRoundLosses
import MatchingPTAS.SamplingExposureLaw

/-! The selected inner design charges both loss of rank and overflow at
the common confidence level. The public threshold is uniform over all
history-dependent eligible sets and local Boolean price tests. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Acquisition OuterCut LoadTransfer SamplingDriver Concentration
open scoped Classical

theorem TuningInput.inner_design_risk {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) {n m u v : ℕ} (x : ℕ) (e : Labels n m u v)
    (G P : Finset (Edge n)) (feas : Feasible G P) (best : ∀Q,Feasible G Q→Q.card≤P.card)
    (sub : e.J⊆G) (sparse : (u:ℝ)≤((t.innerFactor I o i+1:ℕ):ℝ)*P.card)
    (logn : 1+(n:ℝ)≤Real.exp x) (rank : (t.rankGate I).value x≤P.card)
    (rule : (Fin u→Bool)→Fin n→Finset (Edge n)→ℚ) (binary : ∀z v Q,rule z v Q=0 ∨ rule z v Q=1)
    (isolated : ∀z v,rule z v ∅=1) :
    let F:=t.innerFactor I o i
    let outer:=t.outerAt I o
    let g:=t.innerAt I o i
    let gain:=gain_choice W t.weight (τ:ℝ) t.time t.grid t.duration
    let mark:=innerMark outer t.tolerance t.tolPos F gain.choose gain.choose_spec.1 t.time t.duration
    designRisk g.design e g.radius g.degree G P.card g.slack mark.prob mark.atMostOne ((F+1:ℕ):ℝ) rule≤Real.exp (-(x:ℝ)) := by
  intro F outer g gain mark
  let witness:=innerWitness W t.weight (τ:ℝ) t.time t.grid t.duration t.priceTime t.tolerance t.tolPos outer F
  have good:=witness.choose_spec.choose_spec.choose_spec
  have lim:=t.rank_gate_inner I o i x P.card (by positivity) rank
  have pos : 0<g.threshold:=good.1
  have short : g.threshold*(1+(x:ℝ))^g.power≤P.card := by
    apply le_trans _ lim.1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [Nat.cast_nonneg (α:=ℝ) x]) _) pos.le
  exact good.2.2 e G P feas best sub sparse logn short rule binary isolated

theorem TuningInput.inner_exposure_risk {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) {n m u v : ℕ} (x : ℕ) (e : Labels n m u v)
    (G P : Finset (Edge n)) (feas : Feasible G P) (best : ∀Q,Feasible G Q→Q.card≤P.card)
    (sub : e.J⊆G) (sparse : (u:ℝ)≤((t.innerFactor I o i+1:ℕ):ℝ)*P.card)
    (logn : 1+(n:ℝ)≤Real.exp x) (rank : (t.rankGate I).value x≤P.card)
    (rule : (Fin u→Bool)→Fin n→Finset (Edge n)→ℚ) (binary : ∀z v Q,rule z v Q=0 ∨ rule z v Q=1)
    (isolated : ∀z v,rule z v ∅=1) {Γ : Type} (E : Set Γ) :
    let F:=t.innerFactor I o i
    let outer:=t.outerAt I o
    let g:=t.innerAt I o i
    let gain:=gain_choice W t.weight (τ:ℝ) t.time t.grid t.duration
    let mark:=innerMark outer t.tolerance t.tolPos F gain.choose gain.choose_spec.1 t.time t.duration
    let N:=g.design.stages n
    let z:=fun (a : Fin m→Bool) j=>a (e.code (e.marker j))
    let y:=fun (a : Fin m→Bool) j=>a (e.code (e.candidate j))
    let X:=fun a=>g.design.test e g.radius g.degree G P.card (z a) (rule (z a))
    let input:=fun a (d : (X a).Tape N 0)=>(g.design.data e g.radius g.degree G P.card (y a) (z a) (rule (z a)) d).input N
    let mask:=fun a=>e.F g.radius g.degree (z a) (rule (z a))
    let C:=g.archive
    ∀(digits : ∀a j,0<(X a).digits j) (pos : ∀a j,0≤(X a).cfg.size j)
      (next : (a : Fin m→Bool)→(X a).Tape N 0→(Edge n→Bool)→PMF Γ) (actual : PMF Γ),
    actual=exposureLaw mark.prob mark.atMostOne X N digits input pos next →
    (∀a d,∀h∈(coinLaw (arrivalBias (X a).cfg N (input a d).training) (visible_rate_valid _ _ _ (pos a))).support,
      suffixSafe (input a d) (mask a) (C*n+1) (C*P.card+1) ((benchmark e.J (mask a):ℚ)/33-3*g.slack*P.card) h →
        ∀v∈(next a d h).support,v∉E) →
    (actual.toOuterMeasure E).toReal≤Real.exp (-(x:ℝ)) := by
  intro F outer g gain mark N z y X input mask C digits pos next actual equal route
  rw [equal,exposure_event]
  have bound:=rich_design_risk g.design e g.radius g.degree G P.card g.slack mark.prob mark.atMostOne
    ((F+1:ℕ):ℝ) rule E pos next route
  exact bound.trans (t.inner_design_risk I o i x e G P feas best sub sparse logn rank rule binary isolated)

end MatchingPTAS.CausalCall
