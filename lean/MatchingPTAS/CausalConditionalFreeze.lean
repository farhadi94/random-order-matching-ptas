import MatchingPTAS.CausalJournalLaw
import MatchingPTAS.CausalTunedCertificate
import MatchingPTAS.CausalConditionalDesign

/-! A freeze fault on the native physical journal, with arbitrary
remaining groups, is bounded on each attainable earlier state by the
tuned acquisition risk. No conditioning on eventual liveness is used. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver Acquisition Concentration LocalPatterns PriceRound OuterCut UnknownLength EndpointSample
open scoped Classical NNReal
set_option maxHeartbeats 1800000 in
theorem conditional_freeze {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap m D r : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) :
    let a:=t.program I n scoreDen
    let j:=assigned o i.val I (priceID p)
    let recipe:=a.recipes j
    let Y:=t.innerAt I o i
    let A:=Y.design
    let N:=A.stages n
    let den:=fun l=>dyadicCutoff A.par.exponent (A.level n l)
    ∀(G : GraphInput n)(w : Edge n→ℕ)(unit : Record n→ℕ)(f : Frame n a.K cap a.B)
      (guard : Frame n a.K cap a.B→Bool)(id : Edge n≃Fin m)(tab : Fin m→EdgeTicket a.K D)
      (h : FullHistory n a.K cap a.B)(s : Position n a.K cap a.B),
    let c:=a.code (cap:=cap) unit
    let g:=c.group j
    let vote:=promisedVotes c f D id.toEmbedding tab
    let H:=edgeSet (CausalCall.tagged f.boxes vote g.val s.2)
    let J:=edgeSet (s.2.filter (fun x=>c.candidate f.colors j (vote x) x))
    ∀apart : Disjoint H J,
    let e:=Labels.fromSets H J apart id.toEmbedding
    let prev:=clear f.censors[recipe.oldCensor.val] (edgeSet (CausalCall.tagged f.boxes vote recipe.oldStart s.2))
    let rule:=frozenAnswer recipe w (markSide f.colors recipe.cut) (recipe.seedBits.map (markSide f.colors)) prev
    ∀(early late : List (Window a.K×Request)) (q : ℚ) (_ok : 0≤q ∧ q≤1)
      (pr : ℝ≥0) (_posP : 0<pr) (prob : pr<1) (_cast : (q:ℝ)=(pr:ℝ)) (F : ℝ) (γ : ℚ),
    let C:=A.archiveFactor (2*F)
    let E:=freezeFault G c id.toEmbedding g j N recipe w r (C*r) γ
    let col:=dates D m (c.prefixRates j)
    let rest:=fun old y=>(physicalRequests c guard D id.toEmbedding old late y).bind (finishMaster c guard D id.toEmbedding old)
    let close:=fun col y=>(physicalRequests c guard D id.toEmbedding (patchField tab j col) [(.freeze g N,.boundary)] y).bind (rest (patchField tab j col))
    h.reverseEvents=[]→ .mark g∉early.map Prod.fst →
    s∈(physicalRequests c guard D id.toEmbedding tab early (h,G.records)).support →
    (∀f',guard f'=true→shapeGuard f'=true) → (∀x∈G.records,unit x=w x.edge) →
    consumed G s → blank j.val s.1 → s.1.current=some f → f.scratch[j.val]=.frozen (initial n) →
    c.originalRate g=q → (∀l,l<N→2≤den l) → (∀l,l<N→c.referenceRate g l=1/(den l:ℚ)) →
    (∀l,0≤A.size n l)→N≤D→(∀l,l≤N→c.prefixRates j l=∑v∈Finset.range l,A.size n v) →
    ((col.bind (fun u=>(physicalRequests c guard D id.toEmbedding (patchField tab j u)
       (trainRequests g q den N) s).bind (close u))).toOuterMeasure E).toReal≤
        designRisk A e Y.radius Y.degree G.edges r γ pr prob.le F (fun _=>rule) := by
  intro a j recipe Y A N den G w unit f guard id tab h s c g vote H J apart e prev rule early late q ok pr posP prob cast F γ C E col rest close
    start clean past health weights valid blank atF init rate large rates nonneg limit cumulative
  apply physical_design_risk G c guard D id tab g j s valid blank q ok pr prob.le cast rate A e Y.radius Y.degree r γ F
    (fun _=>rule) close E large rates nonneg limit cumulative
  intro z tape u _ hash safe mid path terminal future
  let zh:=fun h=>z (id (e.marker h))
  let X:=fun (v : Fin m→Bool)=>A.test e Y.radius Y.degree G.edges r (fun h=>v (id (e.marker h))) rule
  have positive (v) (l) : 0<(X v).digits l:=by change 0<2^_;positivity
  have body:=dated_reachable G c guard id.toEmbedding tab g s mid valid q ok pr prob.le posP prob cast rate den N X
    (fun _=>rfl) positive large rates z tape path
  obtain ⟨marked,mark,stage⟩:=(PMF.mem_support_bind_iff _ _ _).mp path
  obtain ⟨out,freeze,after⟩:=(PMF.mem_support_bind_iff _ _ _).mp future
  obtain ⟨identity,later⟩:=journal_eof G c guard id.toEmbedding (patchField tab j u) late out terminal after
  have log:=observed_freeze G c guard id.toEmbedding tab (patchField tab j u) early g j N q den h start s mid out terminal
    recipe w clean past body freeze later
  cases state : out.1.current with
  | none=>
    rintro ⟨cert,on,_⟩;rw [log,atF,state] at on;contradiction
  | some term=>
    have same : out∈(physicalRequests c guard D id.toEmbedding tab [(.freeze g N,.boundary)] mid).support:=by
      rwa [control_window] at freeze ⊢
    have eq:=attained_certificate t I n cap m D r o i p G w unit f term guard id.toEmbedding tab s marked mid out z apart
      tape health weights valid atF init mark stage same state u
    have good:=promise_from_suffix _ _ _ _ _ _ _ _ _ eq.1 eq.2.1 eq.2.2 safe
    rintro ⟨cert,on,bad⟩
    rw [log,atF,state,identity] at on
    exact bad (Option.some.inj on ▸ good)

end MatchingPTAS.CausalCall
