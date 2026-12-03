import MatchingPTAS.CausalFixedClocks
import MatchingPTAS.CausalTraceSamples

/-! An equality for the actual known-length failure event as an average of
independently marked original records, including all previously drawn
columns, stage replays, cuts and the complete physical continuation. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources Concentration
variable {n k cap b m : ℕ}

def fullSample (c : CopyCode n k cap b) (spec : Extraction k b) (G : GraphInput n) (r : ℝ)
    (h : FullHistory n k cap b) : SampledRun n k cap b G :=
  liftFrame G h.current (traceExtras c spec r ⟨[],[],h⟩)

theorem full_trace_risk (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (ss : List (Window k×Request)) (G : GraphInput n)
    (id : Edge n ↪ Fin m) (spec : Extraction k b) (r : ℝ) (E : Set (SampledRun n k cap b G)) :
    let D:=stageMax ss
    let A:=(fullSample c spec G r) ⁻¹' E
    ((traceSampleLaw c colors guard ss G spec r).toOuterMeasure E).toReal=
      oneMean (independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)) (fun t=>
        markedRun (cellProcessor (staticCell c guard D id t))
          (fun st tail=>((staticTail c guard D id t st.2 tail).toOuterMeasure A).toReal)
          (ss.map (fun z _=>(requestFraction z.2:ℝ))) (ss.map Prod.fst,tracedStart colors guard) G.records) := by
  intro D A
  let field:=independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)
  let K (t : Fin m→EdgeTicket k D) :=G.uniformOrder.bind (fun xs=>(drawPlan G.records.card ss).bind
      (fun p=>staticRun c guard D id t (blockTrace p xs) (tracedStart colors guard)))
  have extract : traceSampleLaw c colors guard ss G spec r=(field.bind K).map (fullSample c spec G r) := by
    unfold traceSampleLaw
    rw [←eager_full_projection c colors guard ss G id]
    simp only [eagerHistoryLaw,field,K,D,PMF.map_comp,PMF.map_bind,Function.comp_def,staticRun]
    rfl
  rw [extract,PMF.toOuterMeasure_map_apply,finite_bind_event]
  change oneMean field (fun t=>((K t).toOuterMeasure A).toReal)=_
  congr 1;funext t
  exact clocks_given_tickets ..

end MatchingPTAS.CausalCall
