import MatchingPTAS.CausalVisitFields
import MatchingPTAS.CausalFinalSlot
import MatchingPTAS.CausalProgramFaults
import MatchingPTAS.CausalArchiveGrowth
import MatchingPTAS.CausalTerminalFields

/-! Passing only the slot-size and capture faults bounds every prefix
of the terminal bank. This is available before any EOF moment, seed, or
censor tests and uses no assumption on their outcomes. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset OuterCut PriceRound Acquisition Concentration UnknownLength
open scoped Classical
set_option maxHeartbeats 1200000 in
theorem terminal_prices_small {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap m D r : ℕ)
    (G : GraphInput n) (w : Edge n→ℕ) (unit : Record n→ℕ) (id : Edge n↪Fin m) :
    let a:=t.program I n scoreDen
    let c:=a.code (cap:=cap) unit
    ∀(colors : PMF (Vector (Finset (Fin n)) a.B))(guard : Frame n a.K cap a.B→Bool)
      (z : Master n a.K cap a.B m D) (last : Frame n a.K cap a.B),
      z∈(masterLaw c colors guard a.schedule G id D).support → z.2.current=some last →
      (∀j : Fin a.K,isStopped last.boxes[j.val]=false) →
      (∀j,z∉t.priceFault I n cap m D G id w unit r j) →
      (∀o (i : Fin I) p,(slotEdges last.boxes (assigned o i.val I (priceID p))).card≤(t.innerAt I o i).archive*r) ∧
       ∀o : Fin (outerRounds t.gain),
       (prefixGraph last.boxes (o.val*(I+1)*(priceSlots W τ))).card≤t.outerFactor I o*r ∧
       ∀i : Fin I,(prefixGraph last.boxes ((o.val*(I+1)+i.val+1)*(priceSlots W τ))).card≤t.innerFactor I o i*r := by
  intro a c colors guard z last run alive boxes clean
  have each (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) :
      (slotEdges last.boxes (assigned o i.val I (priceID p))).card≤(t.innerAt I o i).archive*r:=by
    let j:=assigned o i.val I (priceID p)
    let g:=c.group j
    let Y:=t.innerAt I o i
    let N:=Y.design.stages n
    let den:=fun l=>dyadicCutoff Y.design.par.exponent (Y.design.level n l)
    obtain ⟨v⟩:=t.price_visit I n cap o i p G unit id colors guard z run
    obtain ⟨entry,term,entered,installed,_,_,_,_,_⟩:=visit_prefixes a unit G colors guard id j g Y.rate den N z last v le_rfl alive boxes
    have blank:=empty_at_install a unit j G guard colors id z.1 z.1 Y.rate den N v.initial v.start v.trained v.installed term v.init v.previous v.training v.freeze installed
    have absent : .mark g∉(a.initialPart g).map Prod.fst:=fun here=>by
      have cmp:=a.earlier_owner g (.mark g) here;exact (Nat.lt_irrefl _) cmp
    have certLog:=v.certificate G c colors guard id (a.initialPart g) (a.finalPart g) g j Y.rate den N z (a.recipes j) w absent
    rw [entered,installed] at certLog
    let cert:=atFreeze c id z.1 g j (a.recipes j) w entry term v.start.2 v.installed.2
    have actual : recordedCertificate G c id g j N (a.recipes j) w z=some cert:=certLog
    have cost:=clean j
    change z∉t.priceFault I n cap m D G id w unit r (assigned o i.val I (priceID p)) at cost
    rw [t.price_fault_at I n cap m D G id w unit r o i p] at cost
    have good:=(snapshot_clean G c id z g j N r (Y.archive*r) (a.recipes j) w Y.slack cert actual).mp cost
    exact (final_slot_weight_and_size c guard id z.1 (a.finalPart g) j g (a.keeps_later unit j)
      v.installed z v.finish term last entry installed alive (boxes j) blank (a.causal_candidates unit term.colors)
      (a.recipes j) w v.start.2 r (Y.archive*r) Y.slack good).2.1
  refine ⟨each,t.archive_growth I n r cap last.boxes ?_ ?_⟩
  · intro o p;have empty:=a.outer_slot_empty unit o p G guard colors id z last alive run
    simp [slotEdges,empty,edgeSet]
  · intro o i idx
    let p : Test W (τ:ℝ):=finProdFinEquiv.symm idx
    have coord : priceID p=idx:=Equiv.apply_symm_apply _ _
    have bound:=each o i p
    rwa [ProgramRecipe.assigned_eq,coord] at bound

end MatchingPTAS.CausalCall
