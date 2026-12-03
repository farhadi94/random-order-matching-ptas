import MatchingPTAS.CausalSeriesEvents
import MatchingPTAS.CausalFrameEOF
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Success of the known-length controller from numerical events on one
joint law of the actual frames, cut coins, prefix and training observations. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset PriceRound Price Resources UnknownLength OuterCut LocalPatterns
open scoped Classical
variable {n k cap b W I O D : ℕ}

/-- An auxiliary run may expose its reference sets and coins to the analyst.
Only the guarded EOF frame is observable by the decoder. -/
structure SampledRun (n k cap b : ℕ) (G : GraphInput n) where
  stopped : Bool
  finalFrame : Frame n k cap b
  source : ∀x∈retained (bankOf finalFrame.boxes), x∈G.records
  samples : ℕ → OuterSamples n
  prefixEdges : Finset (Edge n)
  scale : ℝ

def SampledRun.observed {G : GraphInput n} (u : SampledRun n k cap b G) :=
  if u.stopped then none else some u.finalFrame

abbrev CallFailure (O I W : ℕ) (τ : ℝ) :=
  Unit ⊕ (Fin O ⊕ (Fin O ⊕ (Fin O × Fin I × Test W τ)))

def SampledRun.series {G : GraphInput n} (u : SampledRun n (O*(I+1)*D) cap b G)
    (w : Edge n → ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W) (o : ℕ) :=
  instantiate u.finalFrame.boxes G.edges w (original_records _ G u.source) bounds I D o (u.samples o)

/-- The failure tests use the actually attained cardinality and prefix loss;
they require no estimate on either the optimum gain of a round or the
quality of the terminal graph. -/
def physicalFailure (G : GraphInput n) (w : Edge n → ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W)
    (P : Finset (Edge n)) (ε κ τ β C ξ : ℝ) (hW : 0<W) (T : ℕ → ℕ) (encode : Test W τ → Fin D)
    (i : CallFailure O I W τ) : Set (SampledRun n (O*(I+1)*D) cap b G) :=
  {u| match i with
    | .inl _=>u.stopped=true
    | .inr (.inl o)=>u.stopped=false ∧ ¬CoreBounds (u.series w bounds o.val) I τ C ξ u.scale P u.prefixEdges
    | .inr (.inr (.inl o))=>u.stopped=false ∧
      ¬outerReady G.edges (u.series w bounds o.val).H (u.series w bounds o.val).seed P w (u.samples o.val).χ ε κ
    | .inr (.inr (.inr (o,j,p)))=>u.stopped=false ∧
      ¬slotRank (u.series w bounds o.val) hW τ β u.scale T j.val p (assigned o j.val I (encode p))}

private theorem measure_finite {γ : Type} (p : PMF γ) (E : Set γ) : p.toOuterMeasure E≠⊤ := by
  rw [PMF.toOuterMeasure_apply];exact p.tsum_coe_indicator_ne_top E

private theorem measure_partition {γ : Type} (p : PMF γ) (E : Set γ) :
    (p.toOuterMeasure E).toReal+(p.toOuterMeasure Eᶜ).toReal=1 := by
  rw [←ENNReal.toReal_add (measure_finite _ _) (measure_finite _ _),PMF.toOuterMeasure_apply,
    PMF.toOuterMeasure_apply,←ENNReal.tsum_add]
  have each (x) : E.indicator (⇑p) x+Eᶜ.indicator (⇑p) x=p x := by
    by_cases h : x∈E <;> simp [h]
  simp only [each,p.tsum_coe,ENNReal.toReal_one]

theorem joint_confidence {γ ι : Type} [Fintype ι] (p : PMF γ) (E : Set γ)
    (bad : ι → Set γ) (δ : ι → ℝ)
    (one : ∀i,(p.toOuterMeasure (bad i)).toReal≤δ i)
    (sound : ∀u∈p.support,(∀i,u∉bad i) → u∈E) :
    1-∑i,δ i≤(p.toOuterMeasure E).toReal := by
  classical
  have inc : p.toOuterMeasure Eᶜ≤p.toOuterMeasure (⋃i∈(univ : Finset ι),bad i) := by
    apply p.toOuterMeasure_mono
    intro u h
    by_contra miss
    exact h.1 (sound u h.2 (fun i hi=>miss (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨mem_univ _,hi⟩⟩)))
  have sum:=inc.trans (MeasureTheory.measure_biUnion_finset_le univ bad)
  have bounded:=ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _=>measure_finite _ _)) sum
  rw [ENNReal.toReal_sum (fun i _=>measure_finite _ _)] at bounded
  have sumδ:=bounded.trans (sum_le_sum (fun i _=>one i))
  linarith only [sumδ,measure_partition p E]

/-- The real program, running on a uniform permutation of the original
records, succeeds when its guarded frames satisfy the indicated marginal
failure budgets under their joint law. No independence between calls,
or between their cut, prefix, size and rank events, is required here. -/
theorem known_success_from_frames (ε κ τ β : ℝ) (W : ℕ) (hW : 0<W) (he : 0<ε) (hs : ε≤1/2)
    (hk : 0<κ) (ht : 0<τ) (ht' : τ≤1/32) (hb : 0<β) (fit : 256*τ≤κ) :
    let I:=roundCount W τ β
    let O:=outerRounds κ
    ∃L : ℕ,∃T : ℕ → ℕ,∀C : ℝ,0≤C → ∃ξ : ℝ,0<ξ ∧
    ∀{n cap b D : ℕ} (G : GraphInput n) (w : Edge n → ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W)
      (orig : ∀e∈G.edges,G.w e=(w e:ℚ)) (encode : Test W τ → Fin D)
      (c : CopyCode n (O*(I+1)*D) cap b) (colors : PMF (Vector (Finset (Fin n)) b))
      (allowed : Frame n (O*(I+1)*D) cap b → Bool) (quotas : PMF (List (Window (O*(I+1)*D) × ℕ)))
      (law : PMF (SampledRun n (O*(I+1)*D) cap b G))
      (δ : CallFailure O I W τ → ℝ),
      c.radius=L → c.weightBound=W → (∀x∈G.records,c.units x=w x.edge) →
      law.map SampledRun.observed=frameLaw c colors allowed quotas G →
      let P:=optimumMatching G.edges (fun e=>(w e:ℚ))
      (∀i,(law.toOuterMeasure (physicalFailure G w bounds P ε κ τ β C ξ hW T encode i)).toReal≤δ i) →
      1-∑i,δ i≤((knownCopy c colors allowed quotas).successProbability G (2*ε)).toReal := by
  intro I O
  obtain ⟨L,decoder⟩:=decode_physical ε he hs W hW
  obtain ⟨T,constants⟩:=archive_from_events ε κ τ β W hW he.le hk ht ht' hb fit
  refine ⟨L,T,?_⟩
  intro C hC
  obtain ⟨ξ,hξ,final⟩:=constants C hC
  refine ⟨ξ,hξ,?_⟩
  intro n cap b D G w bounds orig encode c colors allowed quotas law δ rad weightBound units coupled P losses
  let Bad:=physicalFailure (O:=O) (I:=I) (cap:=cap) (b:=b) G w bounds P ε κ τ β C ξ hW T encode
  let Event : Set (SampledRun n (O*(I+1)*D) cap b G):={u|G.good (2*ε) (frameOutput c u.observed)}
  have succ:=joint_confidence law Event Bad δ losses (by
    intro u _ ok
    have live : u.stopped=false := by
      have no:=ok (.inl ())
      change ¬u.stopped=true at no
      simpa using no
    have core (o : Fin O) : CoreBounds (u.series w bounds o.val) I τ C ξ u.scale P u.prefixEdges := by
      by_contra fail
      exact ok (.inr (.inl o)) ⟨live,fail⟩
    have ready (o : Fin O) : outerReady G.edges (u.series w bounds o.val).H (u.series w bounds o.val).seed
        P w (u.samples o.val).χ ε κ := by
      by_contra fail
      exact ok (.inr (.inr (.inl o))) ⟨live,fail⟩
    have slots (o : Fin O) (i : ℕ) (hi : i<I) (p : Test W τ) :
        slotRank (u.series w bounds o.val) hW τ β u.scale T i p (assigned o i I (encode p)) := by
      by_contra fail
      exact ok (.inr (.inr (.inr (o,⟨i,hi⟩,p)))) ⟨live,fail⟩
    have hP:= (optimumMatching_spec G.edges (fun e=>(w e:ℚ))).1
    have quality:= final u.finalFrame.boxes G.edges P w (original_records _ G u.source) bounds
      u.samples encode u.prefixEdges u.scale hP rfl (fun o=>⟨core o,slots o⟩) ready
    have decoded:=decoder c u.finalFrame G w rad weightBound orig bounds units u.source quality
    simpa [Event,SampledRun.observed,live] using decoded)
  unfold OnePass.successProbability
  rw [frame_output,←coupled,PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  exact succ

end MatchingPTAS.CausalCall
