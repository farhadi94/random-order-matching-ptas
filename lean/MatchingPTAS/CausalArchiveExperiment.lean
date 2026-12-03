import MatchingPTAS.CausalTerminalArchive
import MatchingPTAS.CausalMasterMarkRisk

/-! A numerical error measured on a surviving terminal archive can be
charged as if that archive had been fixed before the current original-edge
marks. Restricting the event to small archives is valid even when the
remaining stream, every later decision, and the stopping time depend on
all those marks. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources EndpointSample UnknownLength Concentration
open scoped Classical NNReal
variable {n k cap b m D : ℕ}

def terminalMarkFault (c : CopyCode n k cap b) (g : Fin k) (size : Finset (Edge n)→Prop)
    (bad : Finset (Edge n)→Finset (Edge n)→Prop) : Set (Master n k cap b m D) :=
  fun z=>∃last,z.2.current=some last ∧ (∀j : Fin k,isStopped last.boxes[j.val]=false) ∧
    size (prefixGraph last.boxes g.val) ∧ bad (prefixGraph last.boxes g.val) (edgeSet (journalMarks c g z.2))

theorem given_mark_stopped (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (s y : Position n k cap b)
    (a : Fin m→Bool) (off : s.1.current=none) (reached : y∈(givenMark c guard D id tab g s a).support) :
    y.1.current=none := by
  obtain ⟨xs,_,_,path⟩:=mark_witness c guard D id tab g s y a reached
  let st:=markStart c guard g s.1 ((markOld c g s.1).filter (fun x=>a (id x.edge))).reverse
  have step : y.1∈(ticketOps c guard D id tab (xs.map (.arrival (some (.mark g)))) st).support:=by
    simpa only [followingRows,staticRun,PMF.pure_bind] using path
  exact stopped_persists c guard D id tab _ st y.1 (by simp [st,markStart,off,boundaryFrame,recordEvent]) step

set_option maxHeartbeats 1000000 in
theorem archive_mark_experiment (G : GraphInput n) (c : CopyCode n k cap b)
    (colors : PMF (Vector (Finset (Fin n)) b)) (D : ℕ) (id : Edge n↪Fin m)
    (g : Fin k) (q : ℚ) (ok : 0≤q ∧ q≤1) (p : ℝ≥0) (hp : p≤1)
    (cast : (q:ℝ)=(p:ℝ)) (rate : c.originalRate g=q) (ref : ∀z x,c.ref g z x=beforeHit g.val z)
    (causal : ∀χ,readsEarlier (c.candidate χ)) (early late : List (Window k×Request))
    (before : .mark g∉early.map Prod.fst) (after : .mark g∉late.map Prod.fst)
    (keeps : ∀w∈late.map Prod.fst,∀j : Fin k,j.val<g.val→freezer w≠some (c.group j))
    (size : Finset (Edge n)→Prop) (bad : Finset (Edge n)→Finset (Edge n)→Prop) (err : ℝ) (pos : 0≤err)
    (bound : ∀H : Finset (Edge n),size H→productMean (fun _ : Fin H.card=>sampleCoin p hp)
      (fun v=>if bad H (hits (archiveEdge H) v) then 1 else 0)≤err) :
    let plan:=early++[(.mark g,.random q)]++late
    let E:=terminalMarkFault (D:=D) (m:=m) c g size bad
    ((masterLaw c colors shapeGuard plan G id D).toOuterMeasure E).toReal≤err := by
  intro plan E
  apply master_mark_risk G c shapeGuard colors D id early late g q ok p hp cast rate E err pos
  intro tab ht h hh s hs valid
  let next:=fun y:Position n k cap b=>(physicalRequests c shapeGuard D id tab late y).bind (finishMaster c shapeGuard D id tab)
  let future:=fun a=>(givenMark c shapeGuard D id tab g s a).bind next
  let mu:=independentFields (fun _ : Fin m=>sampleCoin p hp)
  change ((mu.bind future).toOuterMeasure E).toReal≤err
  let H:=s.1.current.elim ∅ (fun f=>fixedReference c D g.val f id tab s.2)
  have route (a : Fin m→Bool) (z : Master n k cap b m D) (reached : z∈(future a).support) (fault : z∈E) :
      size H ∧ bad H (H.filter (fun e=>a (id e))) := by
    obtain ⟨y,mark,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp reached
    obtain ⟨last,alive,live,small,badRun⟩:=fault
    have present : z.2.current≠none:=by simp [alive]
    obtain ⟨tape,_,xs,_,path⟩:=calendar_tail_witness c shapeGuard id tab late y z tail
    have entered : y.1.current≠none:=fun off=>present (stopped_persists c shapeGuard D id tab _ _ _ off path)
    cases on : s.1.current with
    | none=>exact False.elim (entered (given_mark_stopped c shapeGuard id tab g s y a on mark))
    | some f=>
      obtain ⟨term,termOn⟩:∃term,y.1.current=some term:=by cases e:y.1.current <;> simp_all
      have dst : prefixGraph last.boxes g.val=H:=by
        simp only [H,on,Option.elim_some]
        exact terminal_original_archive G c id tab g late keeps s y f term term last on termOn y.1 termOn valid a mark rfl
          (causal _) z alive live tail
      have observed:=original_terminal_marker c shapeGuard id tab g early late before after h G.records (initial_log colors shapeGuard h hh)
        s y f a hs on mark ref y.1 rfl (fun x=>x) z tail present
      have chosen : H=fixedReference c D g.val f id tab s.2:=by simp [H,on]
      rw [dst] at small badRun
      rw [observed,←chosen] at badRun
      exact ⟨small,badRun⟩
  by_cases small : size H
  · apply (mark_projection H id (sampleCoin p hp) future E (bad H) _).trans (bound H small)
    intro a _ good z reached fault
    exact good (route a z reached fault).2
  · have zero : (mu.bind future).toOuterMeasure E=0:=by
      apply ((mu.bind future).toOuterMeasure_apply_eq_zero_iff _).mpr
      apply Set.disjoint_left.mpr
      intro z hz fault
      obtain ⟨a,_,ok⟩:=(PMF.mem_support_bind_iff _ _ _).mp hz
      exact small (route a z ok fault).1
    rwa [zero,ENNReal.toReal_zero]

end MatchingPTAS.CausalCall
