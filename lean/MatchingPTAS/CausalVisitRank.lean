import MatchingPTAS.CausalVisitColors
import MatchingPTAS.CausalElapsedVisit
import MatchingPTAS.CausalTerminalPredicate
import MatchingPTAS.CausalTerminalCandidates
import MatchingPTAS.CausalProgramFaults
import MatchingPTAS.CausalFinalSlot
import MatchingPTAS.CausalArchiveGrowth

/-! A passing native certificate implies the precise numbered-slot
matching event and its final size on the same physical EOF bank. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset UnknownLength OuterCut PriceRound Acquisition Concentration
open scoped Classical
set_option maxHeartbeats 2400000 in
theorem visit_rank {W : ℕ} {τ : ℚ} (t : TuningInput W τ) (I n cap m D r : ℕ)
    (o : Fin (outerRounds t.gain)) (i : Fin I) (p : Test W (τ:ℝ)) (G : GraphInput n)
    (unit : Record n→ℕ) (w : Edge n→ℕ) (bounds : ∀e∈G.edges,1≤w e ∧ w e≤W) (orig : ∀e∈G.edges,G.w e=(w e:ℚ))
    (weights : ∀x∈G.records,unit x=w x.edge) (id : Edge n↪Fin m) :
    let a:=t.program I n scoreDen
    let j:=assigned o i.val I (priceID p)
    let c:=a.code (cap:=cap) unit
    let g:=c.group j
    let old:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
    let Y:=t.innerAt I o i
    let N:=Y.design.stages n
    let den:=fun l=>dyadicCutoff Y.design.par.exponent (Y.design.level n l)
    ∀(colors : PMF (Vector (Finset (Fin n)) a.B))(guard : Frame n a.K cap a.B→Bool)
      (z : Master n a.K cap a.B m D) (last : Frame n a.K cap a.B)
      (source : ∀x∈retained (bankOf last.boxes),x∈G.records)
      (v : GroupVisit G c colors guard id (a.initialPart g) (a.finalPart g) g Y.rate den N z),
    let extra:=traceExtras c a.obs r ⟨[],[],z.2⟩
    let s:=instantiate last.boxes G.edges w (original_records _ G source) bounds I (priceSlots W τ) o.val (extra.samples o.val)
    z.2.current=some last → (∀l : Fin a.K,isStopped last.boxes[l.val]=false) →
    z∉t.priceFault I n cap m D G id w unit r j →
    (∀entry,v.start.1.current=some entry→entry.censors[old.val]=coveredVertices (edgeSet (journalMarks c old z.2))) →
    (∀term,v.installed.1.current=some term→term.censors[g.val]=coveredVertices (edgeSet (journalMarks c g z.2))) →
    slotRank s t.weight (τ:ℝ) (1/33) r t.priceTime i.val p j ∧ (slotEdges last.boxes j).card≤Y.archive*r := by
  intro a j c g old Y N den colors guard z last source v extra s alive boxes cost oldMark newMark
  have coordsAt : coords j=(o,i.succ,p):=by change coords (assigned ..)=_;rw [ProgramRecipe.assigned_eq,coords_slot]
  have owner : g=ProgramRecipe.first o i.succ:= (tuned_clock t I n cap o i p unit).1
  have order : old.val≤g.val:=by rw [owner];exact (period_order (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) o i (priceID p)).1.le
  obtain ⟨entry,term,entered,installed,K,H,_,gate,subset⟩:=visit_prefixes a unit G colors guard id j old Y.rate den N z last v order alive boxes
  have blank:=empty_at_install a unit j G guard colors id z.1 z.1 Y.rate den N v.initial v.start v.trained v.installed term v.init v.previous v.training v.freeze installed
  have absent : .mark g∉(a.initialPart g).map Prod.fst:=fun here=>by
    have cmp:=a.earlier_owner g (.mark g) here;exact (Nat.lt_irrefl _) cmp
  have certLog:=v.certificate G c colors guard id (a.initialPart g) (a.finalPart g) g j Y.rate den N z (a.recipes j) w absent
  rw [entered,installed] at certLog
  let cert:=atFreeze c id z.1 g j (a.recipes j) w entry term v.start.2 v.installed.2
  have actual : recordedCertificate G c id g j N (a.recipes j) w z=some cert:=certLog
  rw [t.price_fault_at I n cap m D G id w unit r o i p] at cost
  have good:=(snapshot_clean G c id z g j N r (Y.archive*r) (a.recipes j) w Y.slack cert actual).mp cost
  have ⟨pure,size,_⟩:=final_slot_weight_and_size c guard id z.1 (a.finalPart g) j g (a.keeps_later unit j)
    v.installed z v.finish term last entry installed alive (boxes j) blank (a.causal_candidates unit term.colors)
    (a.recipes j) w v.start.2 r (Y.archive*r) Y.slack good
  have observations:=a.observations o i
  have fo : a.obs.outerGroup o.val=old:=observations.1
  have fi : a.obs.innerGroup o.val i.val=g:=observations.2.1.trans owner.symm
  have dOld : a.oldDegree o=s.d:=observations.2.2.1.symm
  have L : a.seedLimit o=s.L:=observations.2.2.2.1.symm
  have newD : a.newDegree o i.succ=s.degree i.val:=observations.2.2.2.2.2.2.symm
  have χ:=v.colors_at_entry G c colors guard id (a.initialPart g) (a.finalPart g) g Y.rate den N z entry entered (a.causal_candidates unit)
  have side : markSide entry.colors (a.cut o)=s.side:=by rw [χ];change cutBit _ _=cutBit _ _;rw [observations.2.2.2.2.2.1]
  have tape : (a.bits o).map (markSide entry.colors)=s.zs:=by rw [χ];change List.map _ _=List.map _ (a.obs.seedBits o.val);rw [observations.2.2.2.2.1];rfl
  let base:=a.baseTest j
  have prior : base.oldStart=old.val:=by simp [base,ProgramRecipe.baseTest,coordsAt,old]
  have index : base.oldCensor=old:=by simp [base,ProgramRecipe.baseTest,coordsAt,old]
  have oldStart : old.val=s.start:=by change (o.val*(I+1)+0)*(priceSlots W τ)+0=_;simp [s,instantiate]
  have current : g.val=s.offset i.val:=by rw [owner];rfl
  have saved : fixedReference c D base.oldStart entry id z.1 v.start.2=s.H:=by
    rw [prior,H,oldStart];rfl
  have marked : s.sample i.val=edgeSet (journalMarks c g z.2):=by change markersAt c (a.obs.innerGroup o.val i.val) _=_;rw [fi];rfl
  have curGraph : fixedReference c D g.val entry id z.1 v.start.2=s.K i.val:=by rw [K,current];rfl
  have prev : entry.censors[base.oldCensor.val]=s.X:=by
    change entry.censors[base.oldCensor.val]=coveredVertices (markersAt c (a.obs.outerGroup o.val) _)
    rw [fo];exact (congrArg (fun l : Fin a.K=>entry.censors[l.val]) index).trans (oldMark entry entered)
  have fresh : term.censors[g.val]=coveredVertices (s.sample i.val):=by rw [marked];exact newMark term installed
  have ht : (0:ℚ)<τ:=by exact_mod_cast t.grid
  have mask:=freeze_test a t.weight ht unit o i p id z.1 entry term v.start.2 v.installed.2 s side tape dOld L newD
    (prior.trans oldStart) prev saved curGraph fresh (fun x hx=>weights x (source x hx))
  have passed : edgeSet (G.records \ v.start.2)=s.early i.val:=by
    change _=edgeSet ((beforeMark (a.obs.innerGroup o.val i.val) _).flatMap eventRows).toFinset
    rw [fi];exact (v.elapsed G c colors guard id (a.initialPart g) (a.finalPart g) g Y.rate den N z absent).symm
  have input:=requests_valid G c guard D id z.1 (a.initialPart g) (v.initial,G.records) (initial_ready colors guard G j.val v.initial v.init).2 v.start v.previous
  have genuine (x) (hx : x∈G.records) : (x.weight:ℝ)=(s.data t.weight i.val).wr x.edge:=by
    obtain ⟨edge,wt⟩:=(G.mem_records x).mp hx;rw [wt,orig _ edge];push_cast;rfl
  have graph:=freeze_candidate_graph a unit o i p id z.1 G v.start entry term v.installed.2 s t.weight input entered rfl curGraph passed side.symm genuine
  have subsetGraph:=raw_within_source c id z.1 g j (a.recipes j) w entry term v.start.2 v.installed.2 subset (a.causal_candidates unit term.colors) gate
  have retained : cert.selected⊆edgeSet (s.eligibleSlot t.weight (τ:ℝ) i.val p j):=by
    intro e he
    obtain ⟨x,hx,rfl⟩:=mem_image.mp (pure.symm ▸ he)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,graph ▸ subsetGraph he⟩,rfl⟩
  have gain:= (gain_choice W t.weight (τ:ℝ) t.time t.grid t.duration).choose_spec.2.2.2
  have charge : ((3*Y.slack*r:ℚ):ℝ)≤(1/33:ℝ)*(s.data t.weight i.val).mu (τ:ℝ)/4*r:=by
    push_cast;exact mul_le_mul_of_nonneg_right gain (by positivity)
  exact ⟨freeze_rank s t.weight (τ:ℝ) r t.priceTime i.val p j cert r (Y.archive*r) Y.slack good graph mask retained charge,size⟩

end MatchingPTAS.CausalCall
