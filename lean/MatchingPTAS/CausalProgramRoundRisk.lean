import MatchingPTAS.CausalNumericalMarks
import MatchingPTAS.CausalNumericalSeed
import MatchingPTAS.CausalProgramFaults
import MatchingPTAS.CausalCoreData

/-! All numerical round failures are now events on the same random
permutation and private choices. The bounds can be added after the
chronologically ordered archive errors. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources CausalCommandPlan Finset PriceRound OuterCut LocalPatterns EndpointSample UnknownLength
open scoped Classical
variable {W : ℕ} {τ : ℚ}

def TuningInput.roundFault (t : TuningInput W τ) (n cap m : ℕ) (G : GraphInput n)
    (w : Edge n→ℕ) (unit : Record n→ℕ) (r : ℕ) :
    let a:=t.fixed n
    RoundFault (outerRounds t.gain) t.rounds→Set (Master n a.K cap a.B m (stageMax a.schedule)) :=
  let a:=t.fixed n
  let c:=a.code (cap:=cap) unit
  let M:=optimumMatching G.edges (fun e=>(w e:ℚ))
  fun j=>match j with
    | .inl _=>fun z=>(τ:ℝ)*opt G.edges w<mass w (M∩(fullSample c a.obs G r z.2).prefixEdges)
    | .inr (.inl o)=>
      let g:=ProgramRecipe.first (W:=W) (τ:=τ) o (0 : Fin (t.rounds+1))
      let u:=t.outerAt t.rounds o
      terminalMarkFault c g (fun H=>(H.card:ℝ)≤((t.outerFactor t.rounds o+1:ℕ):ℝ)*r)
        (fun H Z=>u.moment*r<ballCost (clear (coveredVertices Z) H) (u.seedTime*(u.seedLimit+1)+1+2))
    | .inr (.inr (.inl o))=>t.terminalSeedFault t.rounds n cap m _ o scoreDen unit G w M r
    | .inr (.inr (.inr (o,i)))=>
      let g:=ProgramRecipe.first (W:=W) (τ:=τ) o i.succ
      let u:=t.outerAt t.rounds o
      terminalMarkFault c g (fun H=>(H.card:ℝ)≤((t.innerFactor t.rounds o i+1:ℕ):ℝ)*r)
        (fun H Z=>t.tolerance u.moment*r<((EligibilityStability.removed H Z (t.innerAt t.rounds o i).degree).card:ℝ))

set_option maxHeartbeats 1200000 in
theorem TuningInput.round_fault_risk (t : TuningInput W τ) (n cap m : ℕ) (G : GraphInput n)
    (w : Edge n→ℕ) (unit : Record n→ℕ) (id : Edge n↪Fin m) (P : Finset (Edge n))
    (feasible : Feasible G.edges P) (maximum : ∀Q,Feasible G.edges Q→Q.card≤P.card)
    (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W) (x : ℕ) (vertices : 1+(n:ℝ)≤Real.exp x)
    (gate : (t.rankGate t.rounds).value x≤P.card) (short : 8*W*cost (t.fixed n).schedule≤(τ:ℝ))
    (j : RoundFault (outerRounds t.gain) t.rounds) :
    let a:=t.fixed n
    let c:=a.code (cap:=cap) unit
    let p:=masterLaw c (physicalColors n a.seedTime) shapeGuard a.schedule G id (stageMax a.schedule)
    (p.toOuterMeasure (t.roundFault n cap m G w unit P.card j)).toReal≤
      (roundCost (fun o=>(t.outerAt t.rounds o).seedTime) j:ℝ)*Real.exp (-(x:ℝ)) := by
  dsimp only
  let a:=t.fixed n
  let c:=a.code (cap:=cap) unit
  let p:=masterLaw c (physicalColors n a.seedTime) shapeGuard a.schedule G id (stageMax a.schedule)
  let M:=optimumMatching G.edges (fun e=>(w e:ℚ))
  have bench:=scale_benchmark G w (fun e he=>(bounds e he).1) P feasible maximum
  rcases j with ⟨⟩|o|o|⟨o,i⟩
  · let E:Set (SampledRun n a.K cap a.B G):={z|(τ:ℝ)*opt G.edges w<mass w (M∩z.prefixEdges)}
    let read:=fun z:Master n a.K cap a.B m (stageMax a.schedule)=>fullSample c a.obs G P.card z.2
    have eq : p.map read=a.lawGuard unit shapeGuard G P.card:=master_projection c _ shapeGuard a.schedule G id a.obs _
    have risk:=t.fixed_prefix_bound G w bounds unit P feasible maximum x gate short (shapeGuard (cap:=cap))
    simp only [roundFault,roundCost,Nat.cast_one]
    change (p.toOuterMeasure (read ⁻¹' E)).toReal≤(1:ℝ)*Real.exp (-(x:ℝ))
    rw [one_mul,←PMF.toOuterMeasure_map_apply,eq]
    exact risk
  · simp only [roundFault,roundCost,Nat.cast_one,one_mul]
    let risk:=t.actual_moment t.rounds n cap m (stageMax (t.fixed n).schedule) o scoreDen unit G id P.card x vertices gate
    convert! risk using 1
  · have eq : mass w M=opt G.edges w:=rfl
    simp only [roundFault,roundCost,Nat.cast_add,Nat.cast_ofNat]
    let risk:=t.actual_seed t.rounds n cap m (stageMax (t.fixed n).schedule) o scoreDen unit G w M bench.1 eq bounds id P.card x bench.2.2 (by positivity) gate
    convert! risk using 1
  · simp only [roundFault,roundCost,Nat.cast_one,one_mul]
    let risk:=t.actual_censor t.rounds n cap m (stageMax (t.fixed n).schedule) o i scoreDen unit G id P.card x (by positivity) gate
    convert! risk using 1

end MatchingPTAS.CausalCall
