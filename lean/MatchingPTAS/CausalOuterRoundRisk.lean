import MatchingPTAS.CausalRoundLosses
import MatchingPTAS.CausalOuterTruncation
import MatchingPTAS.CausalReplayWindow

/-! For a fixed incoming sparse archive, charge the outer censor, seed, and
cut to one exponential budget. The continuation can inspect all their
random choices. The previous history fixes the archive and its edge labels. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources PriceRound OuterCut Improvement LocalPatterns EndpointSample Concentration
open scoped Classical NNReal

theorem TuningInput.outer_seed_risk {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I : ℕ)
    (o : Fin (outerRounds t.gain)) {n m : ℕ} {Γ : Type} (G P : Finset (Edge n)) (w : Edge n→ℕ)
    (feasible : Feasible G P) (best : mass w P=opt G w) (bounds : ∀e∈G,1≤w e ∧ w e≤W)
    (e : Fin m→Edge n) (source : univ.image e⊆G) (r : ℝ) (x : ℕ) (bench : r≤mass w P)
    (rp : 0≤r) (sparse : (m:ℝ)≤((t.outerFactor I o+1:ℕ):ℝ)*r) (gate : (t.rankGate I).value x≤r)
    (future : (Fin m→Bool)→ColorBlock n→PMF Γ) (E : Set Γ) :
    let a:=t.outerAt I o
    let mark:=outerMark t.ε t.positive W t.weight (t.outerFactor I o) t.time t.duration
    let H:=univ.image e
    let B:=fun z=>trim (clear (coveredVertices (hits e z)) H) a.degree
    let exceptional:=fun z=>t.gain/(8*W)*r<((EligibilityStability.removed H (hits e z) a.degree).card:ℝ)
    (∀z,¬exceptional z → ∀u : ColorBlock n,outerReady G H (seedOutput (B z) w a.seedLimit ∅ u.1) P w u.2 t.ε t.gain →
      ∀v∈(future z u).support,v∉E) →
    (((independentFields (fun _ : Fin m=>sampleCoin mark.prob mark.atMostOne)).bind (fun z=>
      (outerLottery n a.seedTime).bind (future z))).toOuterMeasure E).toReal≤
        ((a.seedTime:ℝ)+2)*Real.exp (-(x:ℝ)) := by
  intro a mark H B exceptional route
  let past:=independentFields (fun _ : Fin m=>sampleCoin mark.prob mark.atMostOne)
  let menu:=outerMenu t.ε t.positive W t.weight
  let exc : Set (Fin m→Bool):={z|exceptional z}
  have rank:=t.rank_gate_outer I o x r (by positivity) gate
  have removed : 16*(x:ℝ)≤t.gain/(8*W)*r := by linarith only [rank.2.1,Nat.cast_nonneg (α:=ℝ) x]
  have trimRisk : (past.toOuterMeasure exc).toReal≤Real.exp (-(x:ℝ)) := by
    rw [finite_event_mean,field_mean]
    exact mark.toTrimTuning.conditional_loss _ _ _ mark.valid e r x removed sparse rp
  have bw : 0<(W:ℝ) := by exact_mod_cast t.weight
  have reg (z : Fin m→Bool) (_ : z∈past.support) (hz : z∉exc) :
      B z⊆H ∧ H⊆G ∧ (∀v,(closedNeighborhood (B z) v).card≤a.degree+1) ∧
        opt H w≤opt (B z) w+(t.gain/8)*mass w P := by
    have all:=censor_seed_inputs H (hits e z) a.degree W w (fun e he=>(bounds e (source he)).2)
    have cnt : ((EligibilityStability.removed H (hits e z) a.degree).card:ℝ)≤t.gain/(8*W)*r := le_of_not_gt hz
    have loss:=mul_le_mul_of_nonneg_left cnt bw.le
    have scale : (W:ℝ)*(t.gain/(8*W)*r)=(t.gain/8)*r := by field_simp
    rw [scale] at loss
    have gainpos:=menu.positive
    have more:=mul_le_mul_of_nonneg_left bench (div_nonneg gainpos.le (by norm_num : (0:ℝ)≤8))
    exact ⟨all.1,source,all.2.1,all.2.2.trans (add_le_add le_rfl (loss.trans more))⟩
  have seedPos : 0<menu.seedTail a.degree := (outerMenuRisk t.ε t.positive W t.weight a.degree).1
  have seed:=mul_le_mul_of_nonneg_left bench seedPos.le
  have tail:=mul_le_mul_of_nonneg_left bench menu.tailPositive.le
  have cutPos : 0<mass w P := by
    by_contra! zero
    have small:=mul_nonpos_of_nonneg_of_nonpos menu.tailPositive.le zero
    linarith only [small,rank.2.2.2,tail,Nat.cast_nonneg (α:=ℝ) x]
  have bound:=(outerMenuRisk t.ε t.positive W t.weight a.degree).2 past G P w (fun _=>H) B exc future E
    feasible best cutPos bounds reg (fun z _ hz=>route z hz)
  have b1 : Real.exp (-menu.seedTail a.degree*mass w P)≤Real.exp (-(x:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [rank.2.2.1,seed,Nat.cast_nonneg (α:=ℝ) x])
  have b2 : Real.exp (-menu.tail*mass w P)≤Real.exp (-(x:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [rank.2.2.2,tail,Nat.cast_nonneg (α:=ℝ) x])
  change _≤(past.toOuterMeasure exc).toReal+(a.seedTime:ℝ)*Real.exp (-menu.seedTail a.degree*mass w P)+Real.exp (-menu.tail*mass w P) at bound
  exact bound.trans (by linarith only [trimRisk,b2,mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α:=ℝ) a.seedTime)])

end MatchingPTAS.CausalCall
