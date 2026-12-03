import MatchingPTAS.CausalFreshOuter
import MatchingPTAS.CausalMasterRisk

/-! On the complete execution, expose the incoming archive first, assign
the original-edge mark times, and only then expose this round's independent
seed and cut. Every subsequent observation and private ticket is retained. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources CausalCommandPlan
open scoped Classical NNReal
variable {n cap m O I W : ℕ} {τ : ℚ}

def ProgramRecipe.beforeOuter (a : ProgramRecipe O I W τ) (o : Fin O) :=
  let g:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
  ((List.finRange a.K).take g.val).flatMap (commandGroup I (priceSlots W τ) (fun j=>(a.spec j).stages)
    (fun j=>(a.spec j).initial) (fun j=>(a.spec j).inverseRate))

theorem ProgramRecipe.outer_commands (a : ProgramRecipe O I W τ) (o : Fin O) :
    let g:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
    a.throughMarker o=a.beforeOuter o++[(.mark g,.random (a.spec g).initial)] := by
  intro g
  let d:=priceSlots W τ
  have pos : 0<d:=Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have valid : g.val<(List.finRange a.K).length:=by simpa using g.isLt
  have take : (List.finRange a.K).take (g.val+1)=(List.finRange a.K).take g.val++[g]:=by
    rw [List.take_succ_eq_append_getElem valid]
    simp
  dsimp only [throughMarker,beforeOuter]
  rw [take,List.flatMap_append,List.flatMap_singleton]
  congr 1
  simp [commandGroup,g,first,groupID,slotID,epoch,Nat.mul_div_left _ pos,d]

theorem ProgramRecipe.master_outer_law (a : ProgramRecipe O I W τ) (o : Fin O)
    (G : GraphInput n) (D : ℕ) (id : Edge n↪Fin m) (unit : Record n→ℕ)
    (tail : List (Window a.K×Request)) (schedule : a.schedule=a.throughMarker o++tail)
    (p : ℝ≥0) (le : p≤1) :
    let g:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
    let q:=(a.spec g).initial
    let c:=a.code (cap:=cap) unit
    let pack:=packColorRows a.seedTime (n:=n)
    let sched:=(List.finRange O).map a.seedTime
    let prior:=draws ((sched.take o.val).map (outerLottery n))
    let later:=draws ((sched.drop (o.val+1)).map (outerLottery n))
    let all:=independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)
    let run:=fun tab=>physicalRequests c shapeGuard D id tab
    let finish:=fun tab s=>(run tab tail s).bind (finishMaster c shapeGuard D id tab)
    0≤q→q≤1→(q:ℝ)=(p:ℝ)→c.originalRate g=q→
    masterLaw c (physicalColors n a.seedTime) shapeGuard a.schedule G id D=
      all.bind fun tab=>prior.bind fun old=>(run tab (a.beforeOuter o) (initialHistory (pack old),G.records)).bind (fun s=>
        (independentFields (fun _ : Fin m=>EndpointSample.sampleCoin p le)).bind fun z=>
          (outerLottery n (a.seedTime o)).bind fun u=>later.bind fun more=>
            (givenMark c shapeGuard D id tab g s z).bind fun y=>
              finish tab (historyColors (pack (old++u::more)) y.1,y.2)) := by
  intro g q c pack sched prior later all run finish q0 q1 cast rate
  unfold masterLaw
  congr 1;funext tab
  have start : (tracedStart (physicalColors n a.seedTime) shapeGuard).bind (fun h=>
        (run tab a.schedule (h,G.records)).bind (finishMaster c shapeGuard D id tab))=
      (tracedStart (physicalColors n a.seedTime) shapeGuard).bind (fun h=>
        (run tab (a.throughMarker o) (h,G.records)).bind (finish tab)) := by
    congr 1;funext h;rw [schedule]
    change (physicalRequests c shapeGuard D id tab (_++_) _).bind _=_
    rw [requests_append,PMF.bind_bind]
  rw [start,a.outer_reveal_law o D id tab unit G.records (finish tab)]
  apply supported_bind;intro old ho
  rw [a.outer_commands o,requests_append,PMF.bind_bind]
  apply supported_bind;intro s hs
  have init : initialHistory (k:=a.K) (cap:=cap) (pack old)∈(tracedStart (PMF.pure (pack old)) shapeGuard).support := by
    rw [initial_law,PMF.pure_map];exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have valid:=requests_valid G c shapeGuard D id tab (a.beforeOuter o) _ (initial_ready _ _ G g.val _ init).2 s hs
  rw [original_mark_law G c shapeGuard D id tab g s valid q ⟨q0,q1⟩ p le cast rate,PMF.bind_bind]
  congr 1;funext z
  rw [PMF.bind_comm (givenMark c shapeGuard D id tab g s z) (outerLottery n (a.seedTime o))]
  congr 1;funext u
  exact PMF.bind_comm _ _ _

end MatchingPTAS.CausalCall
