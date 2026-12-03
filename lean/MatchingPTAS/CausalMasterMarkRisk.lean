import MatchingPTAS.CausalMasterRisk
import MatchingPTAS.CausalArchiveLoss

/-! A censor or ball-moment event can be charged directly on the common
original history at a single marking interval. Older choices, all orders
inside the interval, and all remaining windows are kept in the law. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources EndpointSample
open scoped Classical NNReal
variable {n k cap b m : ℕ}

theorem master_mark_risk (G : GraphInput n) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (colors : PMF (Vector (Finset (Fin n)) b)) (D : ℕ) (id : Edge n↪Fin m)
    (early late : List (Window k×Request)) (g : Fin k) (q : ℚ) (ok : 0≤q ∧ q≤1)
    (p : ℝ≥0) (hp : p≤1) (cast : (q:ℝ)=(p:ℝ)) (rate : c.originalRate g=q)
    (E : Set (Master n k cap b m D)) (err : ℝ) (pos : 0≤err) :
    let plan:=early++[(.mark g,.random q)]++late
    let full:=independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)
    let mu:=independentFields (fun _ : Fin m=>sampleCoin p hp)
    let run:=fun tab=>physicalRequests c guard D id tab
    let next:=fun tab y=>(run tab late y).bind (finishMaster c guard D id tab)
    (∀tab∈full.support,∀h∈(tracedStart colors guard).support,∀s∈(run tab early (h,G.records)).support,
      consumed G s→((mu.bind (fun z=>(givenMark c guard D id tab g s z).bind (next tab))).toOuterMeasure E).toReal≤err)→
    ((masterLaw c colors guard plan G id D).toOuterMeasure E).toReal≤err := by
  intro plan full mu run next conditional
  unfold masterLaw
  apply average_supported_risk _ _ _ _ pos;intro tab ht
  apply average_supported_risk _ _ _ _ pos;intro h hh
  have law : (run tab plan (h,G.records)).bind (finishMaster c guard D id tab)=
      (run tab early (h,G.records)).bind (fun s=>
        (run tab [(.mark g,.random q)] s).bind (next tab)) := by
    simp only [run,plan,requests_append,PMF.bind_bind,next]
  rw [law]
  apply average_supported_risk _ _ _ _ pos;intro s hs
  have good:=(initial_ready colors guard G 0 h hh).2
  have valid:=requests_valid G c guard D id tab early (h,G.records) good s hs
  have sample:=original_mark_law G c guard D id tab g s valid q ok p hp cast rate
  change (((physicalRequests c guard D id tab [(.mark g,.random q)] s).bind (next tab)).toOuterMeasure E).toReal≤err
  rw [sample,PMF.bind_bind]
  exact conditional tab ht h hh s hs valid

end MatchingPTAS.CausalCall
