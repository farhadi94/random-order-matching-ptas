import MatchingPTAS.SamplingMarkedKernel
import MatchingPTAS.TrainingIncrement

/-! One actual physical reference, candidate and degree interval, from
original marked records through the integer score to both updated arrays. -/
noncomputable section
namespace MatchingPTAS.Resources
open Finset CausalCall UnknownLength LocalPatterns PriceRound Improvement Concentration SamplingDriver
open scoped Classical
variable {n k b cap : ℕ}

def PhysicalPriceStages (a : ScoreParameters) (recipe : TestRecipe k b) (C : ℕ) : Prop :=
    ∀{n cap : ℕ} (G : GraphInput n) (w : Edge n→ℕ) (units : Record n→ℕ)
    (oldBox : Vector (Box (Record n) cap) k) (votes : Record n→Vector Bool k) (d : ℕ)
    (arrivals future replay second third : List (Record n)) (mark cand deg : Record n→Bool)
    (χ : Vector (Finset (Fin n)) b) (cs : Vector (Finset (Fin n)) k)
    (N : ℕ→ℕ) (size D : ℕ→ℚ) (i : ℕ) (s : State n), 0<recipe.common →
    (hsize : (arrivals.filter mark).length+replay.length≤cap) →
    fits (votesOf votes) (bankOf oldBox) arrivals →
    (∀x∈arrivals,x∉sourceRows oldBox) → (∀x∈future,x∉sourceRows oldBox ∧ x∉arrivals) →
    (∀x∈sourceRows oldBox,x∈G.records) → (∀x∈arrivals++future,x∈G.records) →
    (∀x∈G.records,units x=w x.edge) →
    let observed:=(arrivals.filter mark).reverse++replay
    observed.toFinset⊆(maskRows oldBox (fun mask _=>beforeHit d mask)).toFinset ∪
      arrivals.toFinset.filter (fun x=>beforeHit d (votes x)) →
    let H:=clear cs[recipe.oldCensor.val] (edgeSet (tagged oldBox votes recipe.oldStart (arrivals++future).toFinset))
    let f:=frozenAnswer recipe w (markSide χ recipe.cut) (recipe.seedBits.map (markSide χ)) H
    let R:=acquisitionRadius recipe
    let K:=(1+2*recipe.newCutoff)^R*recipe.newCutoff
    let cfg:=trainingConfig a R recipe.newCutoff f N size D
    let digits:=dyadicCutoff a.exponent (N i)
    let box:=CausalCall.advance oldBox votes arrivals
    let table:=Vector.ofFn (fun j:Fin (cfg.support+1)=>a.polynomial.eval (j.val:ℚ))
    let program : ScoreKernel:=⟨cfg.radius,cfg.support,K,C,1,digits,cfg.candidateRate i,cfg.size i,table⟩
    let scorer:=fun rows v=>program.integerScore v rows (priceAnswer recipe units χ cs box rows v)
    let batch : Batch n:=⟨(observed.map Record.edge).toFinset,(second.filter cand).map Record.edge,(third.filter deg).map Record.edge⟩
    let ref:=readPhase mark arrivals (.reference s (.live replay (by omega)) : WorkSlot n cap)
    let nums:=readPhase cand second (openCandidates i scorer ref)
    completeStage i (cfg.degreeLimit i) (readPhase deg third (openDegrees nums))=.frozen (SamplingDriver.step cfg i s batch)

set_option maxHeartbeats 800000 in
theorem physical_price_stage_fixed (a : ScoreParameters) (recipe : TestRecipe k b) (C : ℕ)
    (fixed : ExactKernel a.polynomial ((1+2*recipe.newCutoff)^(acquisitionRadius recipe)*recipe.newCutoff) C) :
    PhysicalPriceStages a recipe C := by
  let R:=acquisitionRadius recipe
  let K:=(1+2*recipe.newCutoff)^R*recipe.newCutoff
  intro n cap G w units oldBox votes d arrivals future replay second third mark cand deg χ cs N size D i s hp hsize fitsOld fresh later old input orig observed sample H f R' K' cfg digits box table program scorer batch ref nums
  apply physical_stage cfg i s replay arrivals second third mark cand deg scorer hsize
  intro v
  have marks:=score_after_reference recipe G w units oldBox votes d arrivals future observed χ cs hp a.polynomial K v fitsOld fresh later old input orig sample
  exact integerScore_on_fixed a.polynomial K C fixed cfg i v observed _ table (fun j=>by simp [table]) Nat.one_pos
    (show 0<digits by change 0<2^_;positivity) (show 1≤digits by change 1≤2^_;exact Nat.one_le_two_pow)
    (by rfl) marks

theorem physical_price_stage (a : ScoreParameters) (recipe : TestRecipe k b) :
    ∃C : ℕ,0<C ∧ PhysicalPriceStages a recipe C := by
  obtain ⟨C,A,pC,fixed,_⟩:=kernel_certificate a.polynomial ((1+2*recipe.newCutoff)^(acquisitionRadius recipe)*recipe.newCutoff)
  exact ⟨C,pC,physical_price_stage_fixed a recipe C fixed⟩

theorem physical_price_guard (a : ScoreParameters) (recipe : TestRecipe k b) :
    let K:=(1+2*recipe.newCutoff)^(acquisitionRadius recipe)*recipe.newCutoff
    ∃C A : ℕ,0<C ∧ PhysicalPriceStages a recipe C ∧ BoundedKernel a.polynomial K C A := by
  intro K
  obtain ⟨C,A,pC,exact,bound⟩:=kernel_certificate a.polynomial K
  exact ⟨C,A,pC,physical_price_stage_fixed a recipe C exact,bound⟩

end MatchingPTAS.Resources
