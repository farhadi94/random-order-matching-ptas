import MatchingPTAS.CausalArchiveExperiment
import MatchingPTAS.CausalMarkerSchedule

/-! The two numerical marking losses on the actual physical program.
Failure is measured at EOF on the actual archive, restricted to surviving
sparse runs. The probability bounds include the entire continuation. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset EndpointSample Concentration OuterCut PriceRound LocalPatterns
open scoped Classical NNReal
variable {n cap m D O I W : ℕ} {τ : ℚ}

theorem ProgramRecipe.first_spec (a : ProgramRecipe O I W τ) (o : Fin O) (i : Fin (I+1)) :
    a.spec (ProgramRecipe.first o i)=a.geometry o i := by
  let z : Fin (priceSlots W τ):=⟨0,Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩
  let p : Test W (τ:ℝ):=finProdFinEquiv.symm z
  have code : priceID p=z:=Equiv.apply_symm_apply finProdFinEquiv z
  have idx : ProgramRecipe.first (W:=W) (τ:=τ) o i=slotID o i (priceID p):=by rw [code];rfl
  simp only [ProgramRecipe.spec,idx,coords_slot]

theorem ProgramRecipe.inner_mark_keeps (a : ProgramRecipe O I W τ) (unit : Record n→ℕ) (g : Fin a.K) :
    ∀w∈(a.afterInnerMark g).map Prod.fst,∀j : Fin a.K,j.val<g.val→freezer w≠some ((a.code (cap:=cap) unit).group j) := by
  intro w seen
  simp only [afterInnerMark,List.map_append,List.mem_append,List.map_singleton,List.mem_singleton] at seen
  rcases seen with (body|rfl)|later
  · have train : w∈(trainRequests g (a.spec g).initial (a.spec g).inverseRate (a.spec g).stages).map Prod.fst:=by
      simp only [trainRequests,List.map_append,List.mem_append];exact Or.inr body
    rw [train_cold _ _ _ _ w train];simp
  · exact a.future_keeps_previous unit g _ le_rfl
  · exact a.future_keeps_previous unit g w (a.later_owner g w later).le

theorem TuningInput.actual_moment {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap m D : ℕ)
    (o : Fin (outerRounds t.gain)) (den : Polynomial ℚ→ℕ→ℕ) (unit : Record n→ℕ) (G : GraphInput n)
    (id : Edge n↪Fin m) (r : ℝ) (x : ℕ) (logn : 1+(n:ℝ)≤Real.exp x) (gate : (t.rankGate I).value x≤r) :
    let a:=t.program I n den
    let c:=a.code (cap:=cap) unit
    let g:=ProgramRecipe.first (W:=W) (τ:=τ) o (0 : Fin (I+1))
    let u:=t.outerAt I o
    let small:=fun H:Finset (Edge n)=>(H.card:ℝ)≤((t.outerFactor I o+1:ℕ):ℝ)*r
    let bad:=fun H Z=>u.moment*r<ballCost (clear (coveredVertices Z) H) (u.seedTime*(u.seedLimit+1)+1+2)
    ((masterLaw c (physicalColors n a.seedTime) shapeGuard a.schedule G id D).toOuterMeasure
      (terminalMarkFault c g small bad)).toReal≤Real.exp (-(x:ℝ)) := by
  intro a c g u small bad
  let mark:=outerMark t.ε t.positive W t.weight (t.outerFactor I o) t.time t.duration
  have rate : (a.spec g).initial=mark.rate:=by rw [a.first_spec];rfl
  have dates:=a.outer_marker_schedule o
  rw [dates]
  apply archive_mark_experiment G c _ D id g (a.spec g).initial (rate ▸ ⟨mark.valid.1.le,mark.valid.2.1⟩)
    mark.prob mark.atMostOne (congrArg (fun q:ℚ=>(q:ℝ)) rate) rfl (fun _ _=>rfl) (a.causal_candidates unit) _ _
    (a.mark_isolated g).1 (a.mark_isolated g).2 (fun w hw=>a.future_keeps_previous unit g w (a.later_owner g w hw).le)
    small bad _ (Real.exp_pos _).le
  intro H thin
  simpa only [archive_image] using t.outer_ball_risk I o (archiveEdge H) r x logn thin gate

theorem TuningInput.actual_censor {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap m D : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (den : Polynomial ℚ→ℕ→ℕ) (unit : Record n→ℕ) (G : GraphInput n)
    (id : Edge n↪Fin m) (r : ℝ) (x : ℕ) (rp : 0≤r) (gate : (t.rankGate I).value x≤r) :
    let a:=t.program I n den
    let c:=a.code (cap:=cap) unit
    let g:=ProgramRecipe.first (W:=W) (τ:=τ) o i.succ
    let u:=t.outerAt I o
    let small:=fun H:Finset (Edge n)=>(H.card:ℝ)≤((t.innerFactor I o i+1:ℕ):ℝ)*r
    let bad:=fun H Z=>t.tolerance u.moment*r<((EligibilityStability.removed H Z (t.innerAt I o i).degree).card:ℝ)
    ((masterLaw c (physicalColors n a.seedTime) shapeGuard a.schedule G id D).toOuterMeasure
      (terminalMarkFault c g small bad)).toReal≤Real.exp (-(x:ℝ)) := by
  intro a c g u small bad
  let gain:=gain_choice W t.weight (τ:ℝ) t.time t.grid t.duration
  let mark:=innerMark u t.tolerance t.tolPos (t.innerFactor I o i) gain.choose gain.choose_spec.1 t.time t.duration
  have rate : (a.spec g).initial=mark.rate:=by rw [a.first_spec,t.inner_geometry];rfl
  obtain ⟨dates,clean⟩:=a.inner_marker_schedule o i
  rw [dates]
  apply archive_mark_experiment G c _ D id g (a.spec g).initial (rate ▸ ⟨mark.valid.1.le,mark.valid.2.1⟩)
    mark.prob mark.atMostOne (congrArg (fun q:ℚ=>(q:ℝ)) rate) rfl (fun _ _=>rfl) (a.causal_candidates unit) _ _
    (a.mark_isolated g).1 clean (a.inner_mark_keeps unit g) small bad _ (Real.exp_pos _).le
  intro H thin
  simpa only [archive_image] using t.inner_mark_risk I o i (archiveEdge H) r x rp thin gate

end MatchingPTAS.CausalCall
