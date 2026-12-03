import MatchingPTAS.CausalChronological
import MatchingPTAS.CausalTraceSamples

/-! The terminal probability inequality on the concrete joint trace produced
by the original stream, with chronologically chosen reference tolerances. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources PriceRound OuterCut
open scoped Classical

theorem scheduled_success (ε κ τ β : ℝ) (W : ℕ) (hW : 0<W) (he : 0<ε) (hs : ε≤1/2)
    (hk : 0<κ) (ht : 0<τ) (ht' : τ≤1/32) (hb : 0<β) (fit : 256*τ≤κ) :
    let I:=roundCount W τ β
    let O:=outerRounds κ
    ∃L : ℕ,∃T : ℕ → ℕ,∃ξ : ℝ → ℝ,(∀C,0≤C → 0<ξ C) ∧
    ∀ (C : ℕ → ℝ), (∀o : Fin O,0≤C o.val) →
    ∀{n cap b D : ℕ} (G : GraphInput n) (w : Edge n → ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W)
      (_orig : ∀e∈G.edges,G.w e=(w e:ℚ)) (encode : Test W τ → Fin D)
      (c : CopyCode n (O*(I+1)*D) cap b) (colors : PMF (Vector (Finset (Fin n)) b))
      (allowed : Frame n (O*(I+1)*D) cap b → Bool) (ss : List (Window (O*(I+1)*D) × Request))
      (observations : Extraction (O*(I+1)*D) b) (r : ℝ)
      (δ : CallFailure O I W τ → ℝ),
      c.radius=L → c.weightBound=W → (∀x∈G.records,c.units x=w x.edge) →
      let law:=traceSampleLaw c colors allowed ss G observations r
      let P:=optimumMatching G.edges (fun e=>(w e:ℚ))
      (∀i,(law.toOuterMeasure (physicalFailure G w bounds P ε κ τ β (C (failureOuter i)) (ξ (C (failureOuter i))) hW T encode i)).toReal≤δ i) →
      1-∑i,δ i≤((knownCopy c colors allowed (drawPlan G.records.card ss)).successProbability G (2*ε)).toReal := by
  intro I O
  obtain ⟨L,T,tol,pos,main⟩:=chronological_success ε κ τ β W hW he hs hk ht ht' hb fit
  refine ⟨L,T,tol,pos,?_⟩
  intro C hc n cap b D G w bounds orig encode c colors guard ss observations r δ hr hw units law P budget
  exact main C hc G w bounds orig encode c colors guard (drawPlan G.records.card ss) law δ hr hw units
    (exact_sampled_frames c colors guard ss G observations r) budget

/-- Conditional call estimates can be averaged over a full previous history
with arbitrary discrete probabilities. No conditioning on later cutoffs or
successful guard outcomes is needed. -/
theorem average_risk {α γ : Type*} (prior : PMF α) (kernel : α → PMF γ) (E : Set γ) (δ : ℝ)
    (nonnegative : 0≤δ) (per : ∀h∈prior.support,((kernel h).toOuterMeasure E).toReal≤δ) :
    ((prior.bind kernel).toOuterMeasure E).toReal≤δ := by
  have bounded (h) : (kernel h).toOuterMeasure E≠⊤ := by
    rw [PMF.toOuterMeasure_apply];exact (kernel h).tsum_coe_indicator_ne_top _
  have each (h) : prior h*(kernel h).toOuterMeasure E≤prior h*ENNReal.ofReal δ := by
    by_cases possible : h∈prior.support
    · apply mul_le_mul_of_nonneg_left _ bot_le
      rw [←ENNReal.ofReal_toReal (bounded h)]
      exact ENNReal.ofReal_le_ofReal (per h possible)
    · simp [(prior.apply_eq_zero_iff _).mpr possible]
  have mag:=ENNReal.tsum_le_tsum each
  rw [ENNReal.tsum_mul_right,prior.tsum_coe,one_mul,←PMF.toOuterMeasure_bind_apply] at mag
  have realMag:=ENNReal.toReal_mono ENNReal.ofReal_ne_top mag
  simpa [ENNReal.toReal_ofReal nonnegative] using realMag

end MatchingPTAS.CausalCall
