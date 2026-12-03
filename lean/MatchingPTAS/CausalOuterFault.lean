import MatchingPTAS.CausalProjectedFault
import MatchingPTAS.CausalOuterRoundRisk

/-! At an outer round the mark observations of the fixed incoming edges
pay for every exceptional physical continuation, although the algorithm
also sees the dates of every other original edge. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources PriceRound OuterCut Improvement LocalPatterns EndpointSample Concentration
open scoped Classical NNReal

theorem TuningInput.outer_field_risk {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ)
    (o : Fin (outerRounds t.gain)) {n m v : ℕ} {Γ : Type} (G P : Finset (Edge n)) (w : Edge n→ℕ)
    (feasible : Feasible G P) (best : mass w P=opt G w) (bounds : ∀e∈G,1≤w e ∧ w e≤W)
    (e : Fin v→Edge n) (inc : Fin v↪Fin m) (source : univ.image e⊆G) (r : ℝ) (x : ℕ) (bench : r≤mass w P)
    (rp : 0≤r) (sparse : (v:ℝ)≤((t.outerFactor I o+1:ℕ):ℝ)*r) (gate : (t.rankGate I).value x≤r)
    (future : (Fin m→Bool)→ColorBlock n→PMF Γ) (E : Set Γ) :
    let a:=t.outerAt I o
    let mark:=outerMark t.ε t.positive W t.weight (t.outerFactor I o) t.time t.duration
    let μ:=sampleCoin mark.prob mark.atMostOne
    let H:=univ.image e
    let B:=fun z=>trim (clear (coveredVertices (hits e z)) H) a.degree
    let exceptional:=fun z=>t.gain/(8*W)*r<((EligibilityStability.removed H (hits e z) a.degree).card:ℝ)
    let prior:=independentFields (fun _ : Fin m=>μ)
    let colors:=outerLottery n a.seedTime
    (∀z∈prior.support,let mask:=fun j=>z (inc j)
      ¬exceptional mask→∀u∈colors.support,outerReady G H (seedOutput (B mask) w a.seedLimit ∅ u.1) P w u.2 t.ε t.gain→
      ∀v∈(future z u).support,v∉E) →
    ((prior.bind (fun z=>colors.bind (future z))).toOuterMeasure E).toReal≤
      ((a.seedTime:ℝ)+2)*Real.exp (-(x:ℝ)) := by
  intro a mark μ H B exceptional prior colors route
  let bad : Set ((Fin v→Bool)×ColorBlock n):={pair|exceptional pair.1 ∨
    ¬outerReady G H (seedOutput (B pair.1) w a.seedLimit ∅ pair.2.1) P w pair.2.2 t.ε t.gain}
  have le:=projected_fault inc μ colors future E bad (by
    intro z hz u hu off
    have good:=not_or.mp off
    exact route z hz good.1 u hu (not_not.mp good.2))
  apply le.trans
  exact t.outer_seed_risk I o G P w feasible best bounds e source r x bench rp sparse gate
    (fun z u=>PMF.pure (z,u)) bad (by
      intro z ok u ready out ho
      obtain rfl:=(PMF.mem_support_pure_iff _ _).mp ho
      exact not_or.mpr ⟨ok,not_not.mpr ready⟩)

end MatchingPTAS.CausalCall
