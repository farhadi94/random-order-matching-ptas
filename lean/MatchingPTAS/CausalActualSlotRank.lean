import MatchingPTAS.CausalVisitRank
import MatchingPTAS.CausalGroupCensors
import MatchingPTAS.CausalTerminalFrame

/-! Native EOF rank for the physicalFailure predicate on the actual
projected sample. All official graph, eligibility, weight and time
coordinates are those extracted by fullSample. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset UnknownLength OuterCut PriceRound Acquisition Concentration
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem actual_slot_rank {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap m D r : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) (G : GraphInput n)
    (unit : Record n→ℕ) (w : Edge n→ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W) (orig : ∀e∈G.edges,G.w e=(w e:ℚ))
    (weights : ∀x∈G.records,unit x=w x.edge) (id : Edge n↪Fin m) :
    let a:=t.program I n scoreDen
    let j:=assigned o i.val I (priceID p)
    let c:=a.code (cap:=cap) unit
    let _g:=c.group j
    let Y:=t.innerAt I o i
    let _den:=fun l=>dyadicCutoff Y.design.par.exponent (Y.design.level n l)
    ∀(colors : PMF (Vector (Finset (Fin n)) a.B))(z : Master n a.K cap a.B m D),
    let u:=fullSample c a.obs G r z.2
    z∈(masterLaw c colors shapeGuard a.schedule G id D).support → u.stopped=false →
    z∉t.priceFault I n cap m D G id w unit r j →
    slotRank (u.series w bounds o.val) t.weight (τ:ℝ) (1/33) u.scale t.priceTime i.val p j ∧
    (slotEdges u.finalFrame.boxes j).card≤Y.archive*r := by
  intro a j c g Y den colors z u run yes cost
  have actual:=t.price_visit I n cap o i p G unit id colors shapeGuard z run
  obtain ⟨v⟩:=actual
  cases state : z.2.current with
  | none=>simp [u,fullSample,liftFrame,state] at yes
  | some last=>
    obtain ⟨_,frame,space⟩:=master_live_frame c colors D id G a.schedule a.obs r z run last state
    have source : ∀x∈retained (bankOf last.boxes),x∈G.records:=by rw [←frame];exact u.source
    let old:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
    have own : g=ProgramRecipe.first o i.succ:=(tuned_clock t I n cap o i p unit).1
    have order : old.val≤g.val:=by rw [own];exact (period_order (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) o i (priceID p)).1.le
    obtain ⟨f,endFrame,start,finish,_,_,_,_,_⟩:=visit_prefixes a unit G colors shapeGuard id j old Y.rate den _ z last v order state space
    have cs:=t.visit_censors I n cap o i p G unit id colors z v f endFrame start finish
    have certified:=visit_rank t I n cap m D r o i p G unit w bounds orig weights id colors shapeGuard z last source v state space cost
      (by intro e h;rw [start] at h;cases h;exact cs.1) (by intro e h;rw [finish] at h;cases h;exact cs.2)
    have scale:u.scale=r:=by simp only [u,fullSample,liftFrame,state,dif_pos source];rfl
    have bank : u.series w bounds o.val=instantiate last.boxes G.edges w (original_records _ G source) bounds I
        (priceSlots W τ) o.val ((traceExtras c a.obs r ⟨[],[],z.2⟩).samples o.val):=by
      simp only [u,fullSample,liftFrame,state,dif_pos source,SampledRun.series]
    rw [bank,scale,frame]
    exact certified

end MatchingPTAS.CausalCall
