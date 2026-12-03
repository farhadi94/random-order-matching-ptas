import MatchingPTAS.CausalMarkerCalendar
import MatchingPTAS.CausalJournalFreeze

/-! At a surviving EOF the observed marker is exactly the restricted
original-edge field, and the observed seed and cut use the sampled row. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset UnknownLength
open scoped Classical
variable {n k cap b m D O I W : ℕ} {τ : ℚ}

theorem original_terminal_marker (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k)
    (early late : List (Window k×Request)) (before : .mark g∉early.map Prod.fst) (after : .mark g∉late.map Prod.fst)
    (h : FullHistory n k cap b) (U : Finset (Record n)) (start : h.reverseEvents=[])
    (s y : Position n k cap b) (f : Frame n k cap b) (a : Fin m→Bool)
    (past : s∈(physicalRequests c guard D id tab early (h,U)).support) (on : s.1.current=some f)
    (mark : y∈(givenMark c guard D id tab g s a).support) (ref : ∀q x,c.ref g q x=beforeHit g.val q)
    (post : FullHistory n k cap b) (eq : journalMarks c g post=journalMarks c g y.1)
    (halt : y.1.current=none→post.current=none) (z : Master n k cap b m D)
    (tail : z∈((physicalRequests c guard D id tab late (post,y.2)).bind (finishMaster c guard D id tab)).support)
    (alive : z.2.current≠none) :
    edgeSet (journalMarks c g z.2)=(fixedReference c D g.val f id tab s.2).filter (fun e=>a (id e)) := by
  obtain ⟨p,_,xs,_,go⟩:=calendar_tail_witness c guard id tab late (post,y.2) z tail
  have live : y.1.current≠none:=fun off=>alive (stopped_persists c guard D id tab _ _ _ (halt off) go)
  rw [marker_free_tail c guard id tab late g after _ z tail,eq,original_mark_journal c guard D id tab g s y f a on live mark ref,
    marker_free_prefix c guard id tab early g before _ s past]
  simp [journalMarks,start,edgeSet]

theorem journal_color_kept (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (ops : List (Op (Window k) (Record n)))
    (h z : FullHistory n k cap b) (p : z∈(ticketOps c guard D id tab ops h).support) : z.colors=h.colors := by
  induction ops generalizing h with
  | nil=>simpa [ticketOps,fixedOps] using congrArg FullHistory.colors ((PMF.mem_support_pure_iff _ _).mp p)
  | cons op ops ih=>
    cases op with
    | boundary w=>
      obtain ⟨v,one,run⟩:=(PMF.mem_support_bind_iff _ _ _).mp p
      rw [ih v run]
      cases eq : h.current with
      | none=>simp [tracedOp,eq] at one;subst v;rfl
      | some f=>simp only [tracedOp,eq] at one;obtain ⟨a,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp one;rfl
    | arrival w x=>
      obtain ⟨v,one,run⟩:=(PMF.mem_support_bind_iff _ _ _).mp p
      rw [ih v run]
      cases eq : h.current <;> simp only [ticketArrival,eq,PMF.mem_support_pure_iff] at one <;> subst v <;> rfl

theorem full_samples (c : CopyCode n k cap b) (obs : Extraction k b) (G : GraphInput n) (r : ℝ)
    (h : FullHistory n k cap b) : (fullSample c obs G r h).samples=(traceExtras c obs r ⟨[],[],h⟩).samples := by
  cases eq : h.current with
  | none=>simp [fullSample,liftFrame,eq]
  | some f=>
    by_cases good : ∀x∈retained (bankOf f.boxes),x∈G.records
    · simp only [fullSample,eq,liftFrame,dif_pos good]
    · simp only [fullSample,eq,liftFrame,dif_neg good]

theorem ProgramRecipe.original_round_colors (a : ProgramRecipe O I W τ) (o : Fin O)
    (id : Edge n↪Fin m) (u : Record n→ℕ) (tab : Fin m→EdgeTicket a.K D)
    (old more : List (ColorBlock n)) (length : old.length=o.val)
    (own : ColorBlock n) (outcome : own∈(outerLottery n (a.seedTime o)).support)
    (y : Position n a.K cap a.B) (late : List (Window a.K×Request)) (z : Master n a.K cap a.B m D)
    (G : GraphInput n) (r : ℝ) :
    let χ:=packColorRows a.seedTime (old++own::more)
    let c:=a.code u
    z∈((physicalRequests c shapeGuard D id tab late (historyColors χ y.1,y.2)).bind (finishMaster c shapeGuard D id tab)).support →
    let seen:=(fullSample c a.obs G r z.2).samples o.val
    seen.χ=own.2 ∧ seen.zs=own.1 := by
  intro χ c run seen
  obtain ⟨p,_,xs,_,go⟩:=calendar_tail_witness c shapeGuard id tab late (historyColors χ y.1,y.2) z run
  have color : z.2.colors=χ:=journal_color_kept c shapeGuard id tab _ _ _ go
  have here : (old++own::more)[o.val]?=some own:=by rw [←length];simp
  have fields:=full_samples c a.obs G r z.2
  dsimp only [seen]
  rw [fields]
  change cutBit z.2.colors (a.obs.sideBit o.val)=own.2 ∧ (a.obs.seedBits o.val).map (cutBit z.2.colors)=own.1
  rw [color]
  have index : (⟨o.val%O,Nat.mod_lt _ a.nonempty⟩:Fin O)=o:=Fin.ext (Nat.mod_eq_of_lt o.isLt)
  have x : a.obs.sideBit o.val=a.cut o:=congrArg a.cut index
  have y : a.obs.seedBits o.val=a.bits o:=congrArg a.bits index
  rw [x,y]
  simp only [ProgramRecipe.bits,List.map_map,Function.comp_def]
  exact ⟨read_own_cut n a.seedTime _ o own here,read_own_seed n a.seedTime _ o own here (outer_tape_length _ _ _ outcome)⟩

end MatchingPTAS.CausalCall
