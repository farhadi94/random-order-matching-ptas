import MatchingPTAS.CausalArchiveMarks
import MatchingPTAS.CausalOuterMarkLaw

/-! Exponential probability of an outer fault on the original common
history, with the incoming archive permitted to depend on earlier calls.
Only assertions about individual supported executions remain in the
hypothesis. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources OuterCut PriceRound Improvement LocalPatterns EndpointSample Concentration
open scoped Classical NNReal

set_option maxHeartbeats 1400000 in
theorem TuningInput.outer_master_risk {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n m cap D : ℕ)
    (o : Fin (outerRounds t.gain)) (den : Polynomial ℚ→ℕ→ℕ) (G : GraphInput n) (P : Finset (Edge n))
    (id : Edge n↪Fin m) (unit : Record n→ℕ) (w : Edge n→ℕ) (feasible : Feasible G.edges P)
    (best : mass w P=opt G.edges w) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W) (r : ℝ) (x : ℕ)
    (bench : r≤mass w P) (rp : 0≤r) (gate : (t.rankGate I).value x≤r) :
    let a:=t.program I n den
    let g:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
    let c:=a.code (cap:=cap) unit
    let mark:=outerMark t.ε t.positive W t.weight (t.outerFactor I o) t.time t.duration
    let out:=t.outerAt I o
    let pack:=packColorRows a.seedTime (n:=n)
    let full:=independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)
    let sched:=(List.finRange (outerRounds t.gain)).map a.seedTime
    let prior:=draws ((sched.take o.val).map (outerLottery n))
    let later:=draws ((sched.drop (o.val+1)).map (outerLottery n))
    let clocks:=independentFields (fun _ : Fin m=>sampleCoin mark.prob mark.atMostOne)
    let colors:=outerLottery n out.seedTime
    let run:=fun tab=>physicalRequests c shapeGuard D id tab
    ∀tail,a.schedule=a.throughMarker o++tail→
      let Etype:=Master n a.K cap a.B m D
      ∀E : Set Etype,
      (∀tab∈full.support,∀old∈prior.support,
        ∀s∈(run tab (a.beforeOuter o) (initialHistory (pack old),G.records)).support,
        ∃H : Finset (Edge n),H⊆G.edges ∧ (H.card:ℝ)≤((t.outerFactor I o+1:ℕ):ℝ)*r ∧
          ∀z∈clocks.support,let sample:=H.filter (fun e=>z (id e))
            ((EligibilityStability.removed H sample out.degree).card:ℝ)≤t.gain/(8*W)*r→
            ∀u∈colors.support,outerReady G.edges H (seedOutput (trim (clear (coveredVertices sample) H) out.degree)
              w out.seedLimit ∅ u.1) P w u.2 t.ε t.gain→
            ∀more∈later.support,∀y∈(givenMark c shapeGuard D id tab g s z).support,
            ∀last∈(run tab tail (historyColors (pack (old++u::more)) y.1,y.2)).support,
            ∀v∈(finishMaster c shapeGuard D id tab last).support,v∉E)→
      ((masterLaw c (physicalColors n a.seedTime) shapeGuard a.schedule G id D).toOuterMeasure E).toReal≤
        ((out.seedTime:ℝ)+2)*Real.exp (-(x:ℝ)) := by
  intro a g c mark out pack full sched prior later clocks colors run tail schedule Etype E route
  have dates : (a.spec g).initial=mark.rate:=by
    let price : Fin (priceSlots W τ):=⟨0,Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩
    let pair : Test W (τ:ℝ):=finProdFinEquiv.symm price
    have z : priceID pair=price:=finProdFinEquiv.apply_symm_apply price
    have eq : g=slotID o (0:Fin (I+1)) (priceID pair):=by rw [z];rfl
    simp only [ProgramRecipe.spec,eq,coords_slot]
    change ((t.program I n den).geometry o 0).initial=mark.rate
    simp only [program,Fin.val_zero,if_true]
    rfl
  have nonneg : 0≤((out.seedTime:ℝ)+2)*Real.exp (-(x:ℝ)):=by positivity
  have eq:=a.master_outer_law (cap:=cap) o G D id unit tail schedule mark.prob mark.atMostOne
    (by rw [dates];exact mark.valid.1.le) (by rw [dates];exact mark.valid.2.1) (congrArg (fun q:ℚ=>(q:ℝ)) dates) rfl
  rw [eq]
  apply average_supported_risk _ _ _ _ nonneg;intro tab ht
  apply average_supported_risk _ _ _ _ nonneg;intro old ho
  apply average_supported_risk _ _ _ _ nonneg;intro s hs
  obtain ⟨H,sub,small,clean⟩:=route tab ht old ho s hs
  apply t.outer_archive_risk I o G.edges P H id w feasible best bounds sub r x bench rp small gate _ E
  intro z hz sample count u hu ready v hv
  obtain ⟨more,hm,afterColor⟩:=(PMF.mem_support_bind_iff _ _ _).mp hv
  obtain ⟨y,hy,afterMark⟩:=(PMF.mem_support_bind_iff _ _ _).mp afterColor
  obtain ⟨last,hl,endEvent⟩:=(PMF.mem_support_bind_iff _ _ _).mp afterMark
  exact clean z hz count u hu ready more hm y hy last hl v endEvent

end MatchingPTAS.CausalCall
