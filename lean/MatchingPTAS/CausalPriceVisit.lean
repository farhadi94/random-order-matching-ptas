import MatchingPTAS.CausalTunedClock
import MatchingPTAS.CausalJournalLaw
import MatchingPTAS.CausalEmptyActualSlot

/-! Simultaneously defined on the one common stream, each numbered
slot has a chronological visit carrying its actual entry, freeze, and
remainder, even when the terminal processor has stopped. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset OuterCut PriceRound Acquisition Concentration
open scoped Classical
variable {n k cap b m D : ℕ}
structure GroupVisit (G : GraphInput n) (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (id : Edge n↪Fin m) (pre late : List (Window k×Request))
    (g : Fin k) (q : ℚ) (den : ℕ→ℕ) (N : ℕ) (z : Master n k cap b m D) where
  initial : FullHistory n k cap b
  start : Position n k cap b
  trained : Position n k cap b
  installed : Position n k cap b
  init : initial∈(tracedStart colors guard).support
  previous : start∈(physicalRequests c guard D id z.1 pre (initial,G.records)).support
  training : trained∈(physicalRequests c guard D id z.1 (trainRequests g q den N) start).support
  freeze : installed∈(physicalRequests c guard D id z.1 [(.freeze g N,.boundary)] trained).support
  finish : z∈((physicalRequests c guard D id z.1 late installed).bind (finishMaster c guard D id z.1)).support

theorem master_visit (G : GraphInput n) (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (id : Edge n↪Fin m) (pre late : List (Window k×Request))
    (g : Fin k) (q : ℚ) (den : ℕ→ℕ) (N : ℕ) (z : Master n k cap b m D)
    (run : z∈(masterLaw c colors guard (pre++((trainRequests g q den N++[(.freeze g N,.boundary)])++late)) G id D).support) :
    Nonempty (GroupVisit G c colors guard id pre late g q den N z) :=by
  obtain ⟨tab,_,more⟩:=(PMF.mem_support_bind_iff _ _ _).mp run
  obtain ⟨h,first,later⟩:=(PMF.mem_support_bind_iff _ _ _).mp more
  simp only [requests_append,PMF.bind_bind] at later
  obtain ⟨s,early,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp later
  obtain ⟨u,training,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp tail
  obtain ⟨v,freeze,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp tail
  have same:=(journal_eof G c guard id tab late v z tail).1
  exact ⟨⟨h,s,u,v,first,same.symm ▸ early,same.symm ▸ training,same.symm ▸ freeze,same.symm ▸ tail⟩⟩

theorem GroupVisit.certificate (G : GraphInput n) (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (id : Edge n↪Fin m) (pre late : List (Window k×Request))
    (g j : Fin k) (q : ℚ) (den : ℕ→ℕ) (N : ℕ) (z : Master n k cap b m D) (recipe : TestRecipe k b) (w : Edge n→ℕ)
    (v : GroupVisit G c colors guard id pre late g q den N z) (early : .mark g∉pre.map Prod.fst) :
    recordedCertificate G c id g j N recipe w z=
      v.start.1.current.bind (fun f=>v.installed.1.current.map (fun last=>atFreeze c id z.1 g j recipe w f last v.start.2 v.installed.2)) :=
  observed_freeze G c guard id z.1 z.1 pre g j N q den v.initial (initial_log colors guard _ v.init)
    v.start v.trained v.installed z recipe w early v.previous v.training v.freeze
    (journal_eof G c guard id z.1 late v.installed z v.finish).2

theorem TuningInput.price_visit {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) (G : GraphInput n)
    (unit : Record n→ℕ) (id : Edge n↪Fin m) :
    let a:=t.program I n scoreDen
    let j:=assigned o i.val I (priceID p)
    let c:=a.code (cap:=cap) unit
    let g:=c.group j
    let Y:=t.innerAt I o i
    let den:=fun l=>dyadicCutoff Y.design.par.exponent (Y.design.level n l)
    ∀(colors : PMF (Vector (Finset (Fin n)) a.B))(guard : Frame n a.K cap a.B→Bool)(z : Master n a.K cap a.B m D),
    z∈(masterLaw c colors guard a.schedule G id D).support →
      Nonempty (GroupVisit G c colors guard id (a.initialPart g) (a.finalPart g) g Y.rate den (Y.design.stages n) z) := by
  intro a j c g Y den colors guard z run
  apply master_visit
  exact (tuned_clock t I n cap o i p unit).2.1 ▸ run

end MatchingPTAS.CausalCall
