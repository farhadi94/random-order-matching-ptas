import MatchingPTAS.CausalOuterTerminal
import MatchingPTAS.CausalOuterMasterRisk
import MatchingPTAS.CausalArchiveExperiment

/-! Probability of an insufficient outer seed on the original common
execution. The incoming archive is adaptive, and its terminal size may
depend on the behavior of all later groups. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset UnknownLength OuterCut PriceRound Improvement LocalPatterns EndpointSample
open scoped Classical
variable {W : ℕ} {τ : ℚ}

def TuningInput.terminalSeedFault (t : TuningInput W τ) (I n cap m D : ℕ)
    (o : Fin (outerRounds t.gain)) (den : Polynomial ℚ→ℕ→ℕ) (unit : Record n→ℕ)
    (G : GraphInput n) (w : Edge n→ℕ) (P : Finset (Edge n)) (r : ℝ) :
    Set (Master n (t.program I n den).K cap (t.program I n den).B m D) :=
  let a:=t.program I n den
  let g:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
  let u:=t.outerAt I o
  fun z=>∃last,z.2.current=some last ∧ (∀j : Fin a.K,isStopped last.boxes[j.val]=false) ∧
    let H:=prefixGraph last.boxes g.val
    let marked:=edgeSet (journalMarks (a.code unit) g z.2)
    let observed:=(fullSample (a.code unit) a.obs G r z.2).samples o.val
    (H.card:ℝ)≤((t.outerFactor I o+1:ℕ):ℝ)*r ∧
      ¬outerReady G.edges H (seedOutput (trim (clear (coveredVertices marked) H) u.degree) w u.seedLimit ∅ observed.zs)
        P w observed.χ t.ε t.gain

set_option maxHeartbeats 1400000 in
theorem TuningInput.actual_seed (t : TuningInput W τ) (I n cap m D : ℕ)
    (o : Fin (outerRounds t.gain)) (den : Polynomial ℚ→ℕ→ℕ) (unit : Record n→ℕ)
    (G : GraphInput n) (w : Edge n→ℕ) (P : Finset (Edge n)) (feas : Feasible G.edges P)
    (best : mass w P=opt G.edges w) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W) (id : Edge n↪Fin m)
    (r : ℝ) (x : ℕ) (bench : r≤mass w P) (rp : 0≤r) (gate : (t.rankGate I).value x≤r) :
    let a:=t.program I n den
    let u:=t.outerAt I o
    let E:=t.terminalSeedFault I n cap m D o den unit G w P r
    ((masterLaw (a.code unit) (physicalColors n a.seedTime) shapeGuard a.schedule G id D).toOuterMeasure E).toReal≤
      ((u.seedTime:ℝ)+2)*Real.exp (-(x:ℝ)) := by
  intro a u E
  let c:=a.code (cap:=cap) unit
  let g:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
  have schedule : a.schedule=a.throughMarker o++a.finalPart g:=by
    rw [a.outer_commands o];exact a.outer_marker_schedule o
  apply t.outer_master_risk I n m cap D o den G P id unit w feas best bounds r x bench rp gate (a.finalPart g) schedule E
  intro tab ht old ho s hs
  let pack:=packColorRows a.seedTime (n:=n)
  let H:=s.1.current.elim ∅ (fun f=>fixedReference c D g.val f id tab s.2)
  let F:ℝ:=((t.outerFactor I o+1:ℕ):ℝ)*r
  let pick:=if (H.card:ℝ)≤F then H else ∅
  have nonneg : 0≤F:=mul_nonneg (Nat.cast_nonneg _) rp
  have init : initialHistory (cap:=cap) (k:=a.K) (pack old)∈(tracedStart (PMF.pure (pack old)) shapeGuard).support:=by
    rw [initial_law,PMF.pure_map];exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have valid:=requests_valid G c shapeGuard D id tab (a.beforeOuter o) _ (initial_ready _ _ G g.val _ init).2 s hs
  have source : H⊆G.edges:=by
    cases eq:s.1.current with
    | none=>simp [H,eq]
    | some f=>simpa [H,eq] using incoming_subgraph G c id tab g.val s f eq valid
  have room : (pick.card:ℝ)≤F:=by
    by_cases hy:(H.card:ℝ)≤F
    · simpa only [pick,if_pos hy] using hy
    · simpa only [pick,if_neg hy,Finset.card_empty,Nat.cast_zero] using nonneg
  refine ⟨pick,by by_cases h:(H.card:ℝ)≤F <;> simp [pick,h,source],room,?_⟩
  intro mark _ mask cheap own drawn ready more _ y marked last rest z finish fault
  obtain ⟨endFrame,on,live,small,bad⟩:=fault
  have tail := (PMF.mem_support_bind_iff _ _ _).mpr ⟨last,rest,finish⟩
  have count : old.length=o.val:=by
    have got:=draw_count _ old ho
    simpa only [List.length_map,List.length_take,List.length_finRange,Nat.min_eq_left o.isLt.le] using got
  cases start : s.1.current with
  | none=>
    have stop:=given_mark_stopped c shapeGuard id tab g s y mark start marked
    obtain ⟨_,_,_,_,path⟩:=calendar_tail_witness c shapeGuard id tab (a.finalPart g) _ z tail
    have off:=stopped_persists c shapeGuard D id tab _ _ z.2 (by change y.1.current.map (recolor _)=none;simp [stop]) path
    rw [on] at off;contradiction
  | some f=>
    obtain ⟨graph,marks,side,seeds⟩:=a.outer_terminal_view o id tab G unit old more count own drawn z s y f endFrame mark r hs start marked tail on live
    have chooseH : H=fixedReference c D g.val f id tab s.2:=by simp [H,start]
    rw [←chooseH] at graph marks
    change ((prefixGraph endFrame.boxes g.val).card:ℝ)≤F at small
    rw [graph] at small
    have same : pick=H:=if_pos small
    change outerReady G.edges pick (seedOutput (trim (clear (coveredVertices (pick.filter (fun e=>mark (id e)))) pick) u.degree) w u.seedLimit ∅ own.1)
      P w own.2 t.ε t.gain at ready
    rw [same] at ready
    apply bad
    let seen:=(fullSample c a.obs G r z.2).samples o.val
    change outerReady G.edges (prefixGraph endFrame.boxes g.val)
      (seedOutput (trim (clear (coveredVertices (edgeSet (journalMarks c g z.2))) (prefixGraph endFrame.boxes g.val)) u.degree)
        w u.seedLimit ∅ seen.zs) P w seen.χ t.ε t.gain
    rw [graph,marks,show seen.zs=own.1 from seeds,show seen.χ=own.2 from side]
    exact ready

end MatchingPTAS.CausalCall
