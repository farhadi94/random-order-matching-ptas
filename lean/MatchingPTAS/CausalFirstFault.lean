import MatchingPTAS.CausalProgramExecution

/-! Only the first chronological fault must be charged. These events can use
the physical history, including randomness discarded by the returned frame. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open PriceRound Resources OuterCut Finset
open scoped Classical
variable {Γ : Type} {K : ℕ}

def firstFault (fault : Fin K→Set Γ) (i : Fin K) : Set Γ :=
  {z|z∈fault i ∧ ∀j : Fin K,j < i → z∉fault j}

theorem all_clear {fault : Fin K→Set Γ} {z : Γ} (h : ∀i,z∉firstFault fault i) :
    ∀i,z∉fault i := by
  intro i
  induction i using (measure (fun i : Fin K=>i.val)).wf.induction with
  | h i prior => exact fun hit=>h i ⟨hit,fun j before=>prior j before⟩

def ProgramRecipe.runGuard {O I W n cap : ℕ} {τ : ℚ} (a : ProgramRecipe O I W τ)
    (N : ℕ) (unit : Record n→ℕ) (guard : Frame n a.K cap a.B→Bool) :=
  knownCopy (a.code unit) (physicalColors n a.seedTime) guard (drawPlan N a.schedule)

def ProgramRecipe.lawGuard {O I W n cap : ℕ} {τ : ℚ} (a : ProgramRecipe O I W τ)
    (unit : Record n→ℕ) (guard : Frame n a.K cap a.B→Bool) (G : GraphInput n) (r : ℝ) :=
  traceSampleLaw (a.code unit) (physicalColors n a.seedTime) guard a.schedule G a.obs r

theorem recipe_guard_first_fault (ε κ β : ℝ) (W : ℕ) (τ : ℚ) (hW : 0<W) (he : 0<ε) (hs : ε≤1/2)
    (hk : 0<κ) (ht : 0<(τ:ℝ)) (ht' : (τ:ℝ)≤1/32) (hb : 0<β) (fit : 256*(τ:ℝ)≤κ) :
    let I:=roundCount W τ β
    let O:=outerRounds κ
    ∃L : ℕ,∃T : ℕ→ℕ,∃ξ : ℝ→ℝ,(∀C,0≤C→0<ξ C) ∧
    ∀(C : ℕ→ℝ), (∀o : Fin O,0≤C o.val) →
    ∀(a : ProgramRecipe O I W τ),a.decoderRadius=L → a.priceTime=T →
    ∀ {n cap K : ℕ} (G : GraphInput n) (w : Edge n→ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W),
      (∀e∈G.edges,G.w e=(w e:ℚ)) → ∀(unit : Record n→ℕ), (∀x∈G.records,unit x=w x.edge) →
      ∀(guard : Frame n a.K cap a.B→Bool) (r : ℝ) {Γ : Type} (p : PMF Γ) (readRun : Γ→SampledRun n a.K cap a.B G)
        (fault : Fin K→Set Γ) (δ : Fin K→ℝ),
      p.map readRun=a.lawGuard unit guard G r →
      (∀z∈p.support,(∀j,z∉fault j) → ∀i,readRun z∉physicalFailure G w bounds
        (optimumMatching G.edges (fun e=>(w e:ℚ))) ε κ (τ:ℝ) β
        (C (failureOuter i)) (ξ (C (failureOuter i))) hW a.priceTime priceID i) →
      (∀j,(p.toOuterMeasure (firstFault fault j)).toReal≤δ j) →
      1-∑j,δ j≤((a.runGuard G.records.card unit guard).successProbability G (2*ε)).toReal := by
  intro I O
  obtain ⟨L,T,ξ,positive,thm⟩:=chronological_success_cover ε κ (τ:ℝ) β W hW he hs hk ht ht' hb fit
  refine ⟨L,T,ξ,positive,?_⟩
  intro C hC a decoder t n cap K G w bounds orig unit units guard r Γ p readRun fault δ law clean risk
  apply thm C hC G w bounds orig priceID (a.code unit) (physicalColors n a.seedTime) guard
    (drawPlan G.records.card a.schedule) p readRun (firstFault fault) δ decoder rfl units _ _ risk
  · rw [←PMF.map_comp,law]
    exact exact_sampled_frames ..
  · intro z live safe i
    rw [←t]
    exact clean z live (all_clear safe) i

theorem recipe_first_fault (ε κ β : ℝ) (W : ℕ) (τ : ℚ) (hW : 0<W) (he : 0<ε) (hs : ε≤1/2)
    (hk : 0<κ) (ht : 0<(τ:ℝ)) (ht' : (τ:ℝ)≤1/32) (hb : 0<β) (fit : 256*(τ:ℝ)≤κ) :
    let I:=roundCount W τ β
    let O:=outerRounds κ
    ∃L : ℕ,∃T : ℕ→ℕ,∃ξ : ℝ→ℝ,(∀C,0≤C→0<ξ C) ∧
    ∀(C : ℕ→ℝ), (∀o : Fin O,0≤C o.val) →
    ∀(a : ProgramRecipe O I W τ),a.decoderRadius=L → a.priceTime=T →
    ∀ {n cap K : ℕ} (G : GraphInput n) (w : Edge n→ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W),
      (∀e∈G.edges,G.w e=(w e:ℚ)) → ∀(unit : Record n→ℕ), (∀x∈G.records,unit x=w x.edge) →
      ∀(width : ℕ) (r : ℝ) {Γ : Type} (p : PMF Γ) (readRun : Γ→SampledRun n a.K cap a.B G)
        (fault : Fin K→Set Γ) (δ : Fin K→ℝ),
      p.map readRun=a.law width unit G r →
      (∀z∈p.support,(∀j,z∉fault j) → ∀i,readRun z∉physicalFailure G w bounds
        (optimumMatching G.edges (fun e=>(w e:ℚ))) ε κ (τ:ℝ) β
        (C (failureOuter i)) (ξ (C (failureOuter i))) hW a.priceTime priceID i) →
      (∀j,(p.toOuterMeasure (firstFault fault j)).toReal≤δ j) →
      1-∑j,δ j≤((a.run (cap:=cap) G.records.card width unit).successProbability G (2*ε)).toReal := by
  intro I O
  obtain ⟨L,T,ξ,positive,all⟩:=recipe_guard_first_fault ε κ β W τ hW he hs hk ht ht' hb fit
  refine ⟨L,T,ξ,positive,?_⟩
  intro C hC a decoder time n cap K G w bounds orig unit units width r Γ p readRun fault δ law clean risk
  exact all C hC a decoder time G w bounds orig unit units (frameGuard width) r p readRun fault δ law clean risk

end MatchingPTAS.CausalCall
