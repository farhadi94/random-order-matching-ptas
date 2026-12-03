import MatchingPTAS.CausalComparatorLoss
import MatchingPTAS.CausalElapsedPrefix
import MatchingPTAS.CausalRankCutoff
import MatchingPTAS.CausalFixedProgram

/-! The fixed optimum, the archive scale, and the prefix in the round
inequalities are observables of the same physical execution. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength PriceRound OuterCut CausalCommandPlan
variable {n W O I cap : ℕ} {τ : ℚ}

theorem scale_benchmark (G : GraphInput n) (w : Edge n→ℕ) (lower : ∀e∈G.edges,1≤w e)
    (P : Finset (Edge n)) (feas : Feasible G.edges P) (best : ∀Q,Feasible G.edges Q→Q.card≤P.card) :
    let M:=optimumMatching G.edges (fun e=>(w e:ℚ))
    Feasible G.edges M ∧ M.card≤P.card ∧ (P.card:ℝ)≤opt G.edges w := by
  intro M
  have mf:= (optimumMatching_spec G.edges (fun e=>(w e:ℚ))).1
  refine ⟨mf,best M mf,?_⟩
  apply le_trans _ (mass_le_opt G.edges P w feas)
  simpa [mass] using (sum_le_sum (s:=P) (f:=fun _=>(1:ℝ)) (g:=fun e=>(w e:ℝ))
    (fun e he=>by exact_mod_cast lower e (feas.1 he)))

theorem ProgramRecipe.clock_fields (a : ProgramRecipe O I W τ) (G : GraphInput n) (w : Edge n→ℕ)
    (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W) (unit : Record n→ℕ)
    (guard : Frame n a.K cap a.B→Bool) (r : ℝ) (z) (live : z∈(a.lawGuard unit guard G r).support)
    (o : Fin O) : z.scale=r ∧
      ∀i<I,((z.series (D:=priceSlots W τ) w bounds o.val).early i)⊆z.prefixEdges := by
  obtain ⟨h,can,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp live
  let ex:=traceExtras (a.code unit) a.obs r h
  let z:=liftFrame G h.frame ex
  have fields : z.scale=ex.scale ∧ z.samples=ex.samples ∧ z.prefixEdges=ex.prefixEdges := by
    dsimp only [z,liftFrame]
    cases h.frame with
    | none=>exact ⟨rfl,rfl,rfl⟩
    | some f=>
      by_cases good : ∀x∈retained (bankOf f.boxes),x∈G.records
      · simp only [dif_pos good] <;> trivial
      · simp only [dif_neg good] <;> trivial
  refine ⟨fields.1,?_⟩
  intro i hi
  let j : Fin I:=⟨i,hi⟩
  change (z.samples o.val).elapsed i⊆z.prefixEdges
  rw [fields.2.1,fields.2.2]
  change edgeSet ((beforeMark (a.obs.innerGroup o.val j.val) h).flatMap eventRows).toFinset⊆_
  rw [(a.observations o j).2.1]
  exact physical_elapsed G (a.code unit) (physicalColors n a.seedTime) guard a.schedule _ (a.mark_in_schedule o j.succ) h can

theorem TuningInput.fixed_prefix_bound {τ : ℚ} (t : TuningInput W τ) (G : GraphInput n) (w : Edge n→ℕ)
    (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W) (unit : Record n→ℕ) (P : Finset (Edge n)) (feas : Feasible G.edges P)
    (best : ∀Q,Feasible G.edges Q→Q.card≤P.card) (x : ℕ)
    (gate : (t.rankGate t.rounds).value x≤P.card)
    (short : 8*W*cost (t.fixed n).schedule≤(τ:ℝ)) (guard : Frame n (t.fixed n).K cap (t.fixed n).B→Bool) :
    let M:=optimumMatching G.edges (fun e=>(w e:ℚ))
    (((t.fixed n).lawGuard unit guard G P.card).toOuterMeasure
      {z|(τ:ℝ)*opt G.edges w<mass w (M∩z.prefixEdges)}).toReal≤Real.exp (-(x:ℝ)) := by
  intro M
  have hs:=scale_benchmark G w (fun e he=>(bounds e he).1) P feas best
  have b:=t.rank_gate_prefix t.rounds x P.card (by positivity) gate
  have rank : 8*(W:ℝ)*(x:ℝ)≤(τ:ℝ)*P.card := by
    apply le_trans _ b
    apply mul_le_mul_of_nonneg_left (by linarith only [Nat.cast_nonneg (α:=ℝ) x]) (by positivity)
  exact physical_prefix_loss G w W t.weight M hs.1.1 (fun e he=>(bounds e (hs.1.1 he)).2)
    (t.fixed n).schedule ((t.fixed n).code unit) _ guard (t.fixed n).obs _ _ _ (by positivity)
    t.grid.le (by exact_mod_cast hs.2.1) hs.2.2 short rank

end MatchingPTAS.CausalCall
