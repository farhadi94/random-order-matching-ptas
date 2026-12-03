import MatchingPTAS.CausalTunedDuration
import MatchingPTAS.CausalFirstFault

/-! At fixed accuracy and weight bound, the price grid, number of rounds,
archive cutoffs, all sampling constants and every score table are selected
before the graph arrives. Only the public vertex count indexes the stages. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open CausalCommandPlan Resources Acquisition PriceRound OuterCut Finset

def TuningInput.rounds {W : ℕ} {τ : ℚ} (_t : TuningInput W τ) := roundCount W (τ:ℝ) (1/33)
def TuningInput.fixed {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (n : ℕ) := t.program t.rounds n scoreDen
def TuningInput.moment {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (o : ℕ) := (t.outerAt t.rounds o).moment

theorem fixed_program_guard (ε : ℝ) (he : 0<ε) (hs : ε≤1/2) (W : ℕ) (hW : 0<W) :
    ∃(τ : ℚ)(t : TuningInput W τ), t.ε=ε ∧ (∀n,8*W*cost (t.fixed n).schedule≤(τ:ℝ)) ∧
    ∀ {n cap K : ℕ} (G : GraphInput n) (w : Edge n→ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W),
      (∀e∈G.edges,G.w e=(w e:ℚ)) → ∀(unit : Record n→ℕ),(∀x∈G.records,unit x=w x.edge) →
      ∀(guard : Frame n (t.fixed n).K cap (t.fixed n).B→Bool) (r : ℝ) {Γ : Type} (p : PMF Γ)
        (readRun : Γ→SampledRun n (t.fixed n).K cap (t.fixed n).B G)
        (fault : Fin K→Set Γ) (δ : Fin K→ℝ),
      p.map readRun=(t.fixed n).lawGuard unit guard G r →
      (∀z∈p.support,(∀j,z∉fault j) → ∀i,readRun z∉physicalFailure G w bounds
        (optimumMatching G.edges (fun e=>(w e:ℚ))) ε t.gain (τ:ℝ) (1/33)
        (t.moment (failureOuter i)) (t.tolerance (t.moment (failureOuter i))) hW t.priceTime priceID i) →
      (∀j,(p.toOuterMeasure (firstFault fault j)).toReal≤δ j) →
      1-∑j,δ j≤(((t.fixed n).runGuard G.records.card unit guard).successProbability G (2*ε)).toReal := by
  let menu:=outerMenu ε he W hW
  have hκ:=menu.positive
  obtain ⟨τ,hτ,hi⟩:=exists_rat_btwn (lt_min (by norm_num : (0:ℝ)<1/32) (show 0<menu.gain/256 by positivity))
  obtain ⟨small,fit⟩:=lt_min_iff.mp hi
  let I:=roundCount W (τ:ℝ) (1/33)
  let O:=outerRounds menu.gain
  let k:=numSlots O I W τ
  let time:=(τ:ℝ)/(16*W*((k:ℝ)+1))
  have ht : 0<time := by dsimp only [time];positivity
  obtain ⟨L,T,ξ,positive,bound⟩:=recipe_guard_first_fault ε menu.gain (1/33) W τ hW he hs hκ hτ
    small.le (by norm_num) (by linarith only [fit])
  let t : TuningInput W τ:=⟨ε,he,hW,hτ,time,ht,T,ξ,positive,L⟩
  refine ⟨τ,t,rfl,?_,?_⟩
  · intro n
    have a:=t.duration_bound I n scoreDen
    change cost (t.fixed n).schedule≤(2*(k:ℝ))*time at a
    have paid:=(div_mul_cancel₀ (τ:ℝ) (by positivity : (16*(W:ℝ)*((k:ℝ)+1))≠0))
    change time*(16*(W:ℝ)*((k:ℝ)+1))=(τ:ℝ) at paid
    have nonneg:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) W) ht.le
    nlinarith only [mul_le_mul_of_nonneg_left a (by positivity : 0≤8*(W:ℝ)),paid,nonneg]
  · intro n cap K G w bounds orig unit units guard r Γ p readRun fault δ law clean risk
    exact bound t.moment (fun o=>(t.outerAt t.rounds o.val).momentPositive.le)
      (t.fixed n) rfl rfl G w bounds orig unit units guard r p readRun fault δ law clean risk

theorem fixed_program (ε : ℝ) (he : 0<ε) (hs : ε≤1/2) (W : ℕ) (hW : 0<W) :
    ∃(τ : ℚ)(t : TuningInput W τ), t.ε=ε ∧ (∀n,8*W*cost (t.fixed n).schedule≤(τ:ℝ)) ∧
    ∀ {n cap K : ℕ} (G : GraphInput n) (w : Edge n→ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W),
      (∀e∈G.edges,G.w e=(w e:ℚ)) → ∀(unit : Record n→ℕ),(∀x∈G.records,unit x=w x.edge) →
      ∀(width : ℕ) (r : ℝ) {Γ : Type} (p : PMF Γ)
        (readRun : Γ→SampledRun n (t.fixed n).K cap (t.fixed n).B G)
        (fault : Fin K→Set Γ) (δ : Fin K→ℝ),
      p.map readRun=(t.fixed n).law width unit G r →
      (∀z∈p.support,(∀j,z∉fault j) → ∀i,readRun z∉physicalFailure G w bounds
        (optimumMatching G.edges (fun e=>(w e:ℚ))) ε t.gain (τ:ℝ) (1/33)
        (t.moment (failureOuter i)) (t.tolerance (t.moment (failureOuter i))) hW t.priceTime priceID i) →
      (∀j,(p.toOuterMeasure (firstFault fault j)).toReal≤δ j) →
      1-∑j,δ j≤(((t.fixed n).run (cap:=cap) G.records.card width unit).successProbability G (2*ε)).toReal := by
  obtain ⟨τ,t,eq,short,all⟩:=fixed_program_guard ε he hs W hW
  refine ⟨τ,t,eq,short,?_⟩
  intro n cap K G w bounds orig unit units width r Γ p readRun fault δ law clean risk
  exact all G w bounds orig unit units (frameGuard width) r p readRun fault δ law clean risk

end MatchingPTAS.CausalCall
