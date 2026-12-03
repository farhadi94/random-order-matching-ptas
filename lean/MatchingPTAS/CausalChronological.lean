import MatchingPTAS.CausalKnownSuccess

/-! The previous outer archive bounds the moments of the new reference
sample. Its radius and moment constant may increase with the outer round.
Each new removal tolerance is chosen *after* that moment constant and
does not constrain the sizes of any later outer archives. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset PriceRound Price Resources UnknownLength OuterCut LocalPatterns
open scoped Classical
variable {n k cap b W O I D : ℕ}
theorem chronological_archive (ε κ τ β : ℝ) (W : ℕ) (hW : 0<W) (he : 0≤ε) (hk : 0<κ)
    (ht : 0<τ) (ht' : τ≤1/32) (hb : 0<β) (fit : 256*τ≤κ) :
    let I:=roundCount W τ β
    let O:=outerRounds κ
    ∃T : ℕ → ℕ,∃ξ : ℝ → ℝ,(∀C,0≤C → 0<ξ C) ∧
    ∀ (C : ℕ → ℝ), (∀o : Fin O,0≤C o.val) → ∀{n cap D : ℕ}
      (B : Vector (Box (Record n) cap) (O*(I+1)*D)) (G P : Finset (Edge n)) (w : Edge n→ ℕ)
      (source : retainedGraph (bankOf B)⊆G) (weights : ∀e∈G,1≤w e ∧ w e≤W)
      (data : ℕ→ OuterSamples n) (encode : Test W τ→ Fin D) (E : Finset (Edge n)) (r : ℝ),
      let s:=fun i=>instantiate B G w source weights I D i (data i)
      Feasible G P →  mass w P=opt G w →
      (∀o : Fin O,ComparisonEvents (s o.val) hW I τ β (C o.val) (ξ (C o.val)) r T P E (fun i p=>assigned o i I (encode p))) →
      (∀o : Fin O,outerReady G (s o.val).H (s o.val).seed P w (data o.val).χ ε κ) →
      ∃M,Feasible (retainedGraph (bankOf B)) M ∧ (1-ε)*opt G w≤mass w M := by
  intro I O
  obtain ⟨T,atC⟩:=inner_terminal W hW τ β ht ht' hb
  let ξ : ℝ → ℝ:=fun C=>if h : 0≤C then (atC C h).choose else 1
  refine ⟨T,ξ,fun C h=>by simpa only [ξ,dif_pos h] using (atC C h).choose_spec.1,?_⟩
  intro C hC
  intro n cap D B G P w source weights data encode E r s hP optP good ready
  let H:=fun i=>(s i).H
  let M:=fun i=>(s i).seed
  let χ:=fun i=>(data i).χ
  have step (i) : (s i).K I=H (i+1) := by
    change prefixGraph B ((i*(I+1)+(I+1))*D)=prefixGraph B ((i+1)*(I+1)*D)
    rw [Nat.succ_mul i (I+1)]
  have grow (i) : H i⊆H (i+1) := step i ▸ (s i).H_sub I
  have Cmp (i) (hi : i<O) : Inner G (H i) (H (i+1)) (M i) P w (χ i) ((κ/8)*mass w P) := by
    let o : Fin O:=⟨i,hi⟩
    let slots:=fun j p=>assigned o j I (encode p)
    have ok:=good o
    have cutoffs : ξ (C i)=(atC (C i) (hC o)).choose := dif_pos (hC o)
    have fresh:=ok.removed
    rw [cutoffs] at fresh
    have completed:=(atC (C i) (hC o)).choose_spec.2 (s i) P E r slots ok.scale.1 ok.scale.2 ok.chronological ok.prefixLoss
      ok.ballMoment fresh (fun j hj p=>assigned_inside o j I hj (encode p)) ok.slots
    intro Q hf extP
    obtain ⟨Q',inB,performance⟩:=completed Q hf extP
    refine ⟨Q',step i ▸ inB,?_⟩
    have nn : 0≤mass w P := by unfold mass;positivity
    have budget : 32*τ≤κ/8 := by linarith only [fit]
    exact performance.trans (add_le_add (le_refl _) (optP ▸ mul_le_mul_of_nonneg_right budget nn))
  have terminal:=terminal_sparse G P w ε κ he hk hP optP H M χ (fun i=>(H (i+1)).card)
    (by change prefixGraph B (0*(I+1)*D)=∅;simp [prefix_zero])
    (fun i=>(prefix_kept B _).trans source) (fun i _=>grow i) (fun i _=>Nat.le_add_left _ _)
    (fun i hi=>⟨(ready ⟨i,hi⟩).1,(ready ⟨i,hi⟩).2.1⟩) (fun i hi=>(ready ⟨i,hi⟩).2.2) Cmp
  obtain ⟨matchEdges,hm,_,quality⟩:=terminal.2
  exact ⟨matchEdges,⟨hm.1.trans (prefix_kept _ _),hm.2⟩,quality⟩

def failureOuter : CallFailure O I W τ → ℕ
  | .inl _=>0
  | .inr (.inl o)=>o.val
  | .inr (.inr (.inl o))=>o.val
  | .inr (.inr (.inr (o,_,_)))=>o.val

/-- Faults may depend on private randomness that the returned frame discards.
The event argument uses only that a run with no charged faults satisfies
the deterministic inequalities for all rounds. -/
theorem chronological_success_cover (ε κ τ β : ℝ) (W : ℕ) (hW : 0<W) (he : 0<ε) (hs : ε≤1/2)
    (hk : 0<κ) (ht : 0<τ) (ht' : τ≤1/32) (hb : 0<β) (fit : 256*τ≤κ) :
    let I:=roundCount W τ β
    let O:=outerRounds κ
    ∃L : ℕ,∃T : ℕ → ℕ,∃ξ : ℝ → ℝ,(∀C,0≤C → 0<ξ C) ∧
    ∀ (C : ℕ → ℝ), (∀o : Fin O,0≤C o.val) →
    ∀{n cap b D : ℕ} (G : GraphInput n) (w : Edge n → ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W)
      (_orig : ∀e∈G.edges,G.w e=(w e:ℚ)) (encode : Test W τ → Fin D)
      (c : CopyCode n (O*(I+1)*D) cap b) (colors : PMF (Vector (Finset (Fin n)) b))
      (allowed : Frame n (O*(I+1)*D) cap b → Bool) (quotas : PMF (List (Window (O*(I+1)*D) × ℕ)))
      {Γ ι : Type} [Fintype ι] (law : PMF Γ) (readRun : Γ→SampledRun n (O*(I+1)*D) cap b G)
      (fault : ι→Set Γ) (δ : ι→ℝ),
      c.radius=L → c.weightBound=W → (∀x∈G.records,c.units x=w x.edge) →
      law.map (SampledRun.observed ∘ readRun)=frameLaw c colors allowed quotas G →
      let P:=optimumMatching G.edges (fun e=>(w e:ℚ))
      (∀z∈law.support,(∀j,z∉fault j) → ∀i,readRun z∉physicalFailure G w bounds P ε κ τ β
        (C (failureOuter i)) (ξ (C (failureOuter i))) hW T encode i) →
      (∀j,(law.toOuterMeasure (fault j)).toReal≤δ j) →
      1-∑i,δ i≤((knownCopy c colors allowed quotas).successProbability G (2*ε)).toReal := by
  intro I O
  obtain ⟨L,decoder⟩:=decode_physical ε he hs W hW
  obtain ⟨T,ξ,hξ,byRound⟩:=chronological_archive ε κ τ β W hW he.le hk ht ht' hb fit
  refine ⟨L,T,ξ,hξ,?_⟩
  intro C hC
  intro n cap b D G w bounds orig encode c colors allowed quotas Γ ι inst law readRun fault δ rad weightBound units coupled P cover losses
  let Bad:=fun i : CallFailure O I W τ=>physicalFailure (O:=O) (I:=I) (cap:=cap) (b:=b) G w bounds P ε κ τ β (C (failureOuter i)) (ξ (C (failureOuter i))) hW T encode i
  let Event : Set Γ:={z|G.good (2*ε) (frameOutput c (readRun z).observed)}
  have succ:=joint_confidence law Event fault δ losses (by
    intro z hz clean
    let u:=readRun z
    have ok : ∀i,u∉Bad i:=cover z hz clean
    have live : u.stopped=false := by
      have no:=ok (.inl ())
      change ¬u.stopped=true at no
      simpa using no
    have core (o : Fin O) : CoreBounds (u.series w bounds o.val) I τ (C o.val) (ξ (C o.val)) u.scale P u.prefixEdges := by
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
    have quality:= byRound C hC u.finalFrame.boxes G.edges P w (original_records _ G u.source) bounds
      u.samples encode u.prefixEdges u.scale hP rfl (fun o=>⟨core o,slots o⟩) ready
    have decoded:=decoder c u.finalFrame G w rad weightBound orig bounds units u.source quality
    change G.good (2*ε) (frameOutput c u.observed)
    simpa [SampledRun.observed,live] using decoded)
  unfold OnePass.successProbability
  rw [frame_output,←coupled,PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  exact succ

theorem chronological_success (ε κ τ β : ℝ) (W : ℕ) (hW : 0<W) (he : 0<ε) (hs : ε≤1/2)
    (hk : 0<κ) (ht : 0<τ) (ht' : τ≤1/32) (hb : 0<β) (fit : 256*τ≤κ) :
    let I:=roundCount W τ β
    let O:=outerRounds κ
    ∃L : ℕ,∃T : ℕ → ℕ,∃ξ : ℝ → ℝ,(∀C,0≤C → 0<ξ C) ∧
    ∀ (C : ℕ → ℝ), (∀o : Fin O,0≤C o.val) →
    ∀{n cap b D : ℕ} (G : GraphInput n) (w : Edge n → ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W)
      (_orig : ∀e∈G.edges,G.w e=(w e:ℚ)) (encode : Test W τ → Fin D)
      (c : CopyCode n (O*(I+1)*D) cap b) (colors : PMF (Vector (Finset (Fin n)) b))
      (allowed : Frame n (O*(I+1)*D) cap b → Bool) (quotas : PMF (List (Window (O*(I+1)*D) × ℕ)))
      (law : PMF (SampledRun n (O*(I+1)*D) cap b G))
      (δ : CallFailure O I W τ → ℝ),
      c.radius=L → c.weightBound=W → (∀x∈G.records,c.units x=w x.edge) →
      law.map SampledRun.observed=frameLaw c colors allowed quotas G →
      let P:=optimumMatching G.edges (fun e=>(w e:ℚ))
      (∀i,(law.toOuterMeasure (physicalFailure G w bounds P ε κ τ β (C (failureOuter i)) (ξ (C (failureOuter i))) hW T encode i)).toReal≤δ i) →
      1-∑i,δ i≤((knownCopy c colors allowed quotas).successProbability G (2*ε)).toReal := by
  intro I O
  obtain ⟨L,T,ξ,positive,theoremFor⟩:=chronological_success_cover ε κ τ β W hW he hs hk ht ht' hb fit
  refine ⟨L,T,ξ,positive,?_⟩
  intro C hC n cap b D G w bounds orig encode c colors allowed quotas law δ radius weight units coupled P risk
  let fault:=fun i : CallFailure O I W τ=>physicalFailure (cap:=cap) (b:=b) G w bounds P ε κ τ β
    (C (failureOuter i)) (ξ (C (failureOuter i))) hW T encode i
  exact theoremFor C hC G w bounds orig encode c colors allowed quotas law id fault δ radius weight units coupled
    (fun _ _ clean=>clean) risk

end MatchingPTAS.CausalCall
