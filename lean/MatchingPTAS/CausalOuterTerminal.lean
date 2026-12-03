import MatchingPTAS.CausalTerminalArchive

/-! Identification of the incoming graph, its marked original edges, and
the fresh outer seed and side coloring on a surviving complete run. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset UnknownLength
open scoped Classical
variable {n cap m D O I W : ℕ} {τ : ℚ}

theorem incoming_subgraph {k b : ℕ} (G : GraphInput n) (c : CopyCode n k cap b)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (q : ℕ) (s : Position n k cap b)
    (f : Frame n k cap b) (on : s.1.current=some f) (valid : consumed G s) :
    fixedReference c D q f id tab s.2⊆G.edges := by
  rw [←edgeSet_records G]
  apply Finset.image_subset_image
  intro x hx
  rcases mem_union.mp hx with old|fresh
  · have kept:= (List.mem_filter.mp (List.mem_toFinset.mp old)).1
    obtain ⟨j,hj⟩:=(sourceRows_iff _ _).mp kept
    exact (mem_sdiff.mp (((valid.2 f on) j).1 x hj)).1
  · exact valid.1 (mem_filter.mp fresh).1

theorem ProgramRecipe.outer_terminal_view (a : ProgramRecipe O I W τ) (o : Fin O)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket a.K D) (G : GraphInput n) (unit : Record n→ℕ)
    (old more : List (ColorBlock n)) (count : old.length=o.val) (own : ColorBlock n)
    (draw : own∈(outerLottery n (a.seedTime o)).support) (z : Master n a.K cap a.B m D)
    (s y : Position n a.K cap a.B) (f last : Frame n a.K cap a.B) (mark : Fin m→Bool) (r : ℝ) :
    let c:=a.code (cap:=cap) unit
    let g:=ProgramRecipe.first (W:=W) (τ:=τ) o (0:Fin (I+1))
    let χ:=packColorRows a.seedTime old
    let ψ:=packColorRows a.seedTime (old++own::more)
    let h:=initialHistory (k:=a.K) (cap:=cap) χ
    let seen:=(fullSample c a.obs G r z.2).samples o.val
    ∀(_ : s∈(physicalRequests c shapeGuard D id tab (a.beforeOuter o) (h,G.records)).support),
    s.1.current=some f → y∈(givenMark c shapeGuard D id tab g s mark).support →
    z∈((physicalRequests c shapeGuard D id tab (a.finalPart g) (historyColors ψ y.1,y.2)).bind (finishMaster c shapeGuard D id tab)).support →
    z.2.current=some last → (∀j : Fin a.K,isStopped last.boxes[j.val]=false) →
    let H:=fixedReference c D g.val f id tab s.2
    prefixGraph last.boxes g.val=H ∧ edgeSet (journalMarks c g z.2)=H.filter (fun e=>mark (id e)) ∧
      seen.χ=own.2 ∧ seen.zs=own.1 := by
  intro c g χ ψ h seen past on sampled tail alive live H
  have init : h∈(tracedStart (PMF.pure χ) shapeGuard).support:=by
    rw [initial_law,PMF.pure_map];exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have valid:=requests_valid G c shapeGuard D id tab (a.beforeOuter o) (h,G.records) (initial_ready _ _ G g.val _ init).2 s past
  obtain ⟨ops,_,_,path⟩:=calendar_prefix_witness c shapeGuard id tab _ _ _ past
  have fixed : fixedColor χ h:=by intro v eq;change some (emptyFrame χ)=some v at eq;cases eq;rfl
  have color : f.colors=χ:=kept_color c D id tab χ (a.causal_candidates unit χ) _ h s.1 fixed path f on
  obtain ⟨_,_,_,_,suffix⟩:=calendar_tail_witness c shapeGuard id tab _ _ z tail
  have active : y.1.current≠none:=by
    intro off
    have fail:=stopped_persists c shapeGuard D id tab _ _ z.2 (by change y.1.current.map (recolor ψ)=none;simp [off]) suffix
    rw [alive] at fail;contradiction
  obtain ⟨v,hv⟩:∃v,y.1.current=some v:=by cases eq:y.1.current <;> simp_all
  have col := (original_mark_censor c shapeGuard D id tab g s y f v mark (fun _ _=>rfl) on hv sampled).2.1
  have agree (j : Fin a.K) (early : j.val<g.val) : c.candidate v.colors j=c.candidate ψ j:=by
    rw [col,color]
    apply a.candidate_colors unit
    apply a.pack_prior _ (own::more)
    rw [count]
    apply slot_before_outer j o
    simpa [g,ProgramRecipe.first,groupID,slotID,epoch] using early
  have painted : (historyColors ψ y.1).current=some (recolor ψ v):=by simp [historyColors,hv]
  have rem:=fun w hw=>a.future_keeps_previous (cap:=cap) unit g w (a.later_owner g w hw).le
  refine ⟨terminal_original_archive G c id tab g (a.finalPart g) rem s y f v (recolor ψ v) last on hv _ painted valid mark sampled
    (reference_prefix_colors c id tab g.val v y.2 ψ (a.causal_candidates unit) agree) (a.causal_candidates unit _) z alive live tail,?_,?_⟩
  · exact original_terminal_marker c shapeGuard id tab g (a.beforeOuter o) (a.finalPart g) (a.mark_isolated g).1 (a.mark_isolated g).2 h G.records rfl
      s y f mark past on sampled (fun _ _=>rfl) (historyColors ψ y.1) (journal_colors c g ψ y.1)
      (by intro off;simp [historyColors,off]) z tail (by simp [alive])
  · exact a.original_round_colors o id unit tab old more count own draw y (a.finalPart g) z G r tail

end MatchingPTAS.CausalCall
