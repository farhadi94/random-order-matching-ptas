import MatchingPTAS.CausalPriceVisit
import MatchingPTAS.CausalMasterRisk

/-! At an arbitrary chronological cut the resampled current ticket column
produces a reachable run of the very same program. All earlier archive
classifications of its original records are preserved. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset
open scoped Classical
variable {n k cap b m D : ℕ}

theorem patch_support (c : CopyCode n k cap b) (tab : Fin m→EdgeTicket k D) (j : Fin k) (u : Fin m→Fin (D+2)→Bool)
    (full : tab∈(independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)).support)
    (used : u∈(dates D m (c.prefixRates j)).support) :
    patchField tab j u∈(independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)).support := by
  rw [←patch_dates D c.prefixRates j]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨tab,full,(PMF.mem_support_map_iff _ _ _).mpr ⟨u,used,rfl⟩⟩

theorem bridge_cut (G : GraphInput n) (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (id : Edge n↪Fin m) (j : Fin k) (pre late : List (Window k×Request))
    (g : Fin k) (q : ℚ) (den : ℕ→ℕ) (N : ℕ) (tab : Fin m→EdgeTicket k D) (u : Fin m→Fin (D+2)→Bool)
    (h : FullHistory n k cap b) (s : Position n k cap b) (z : Master n k cap b m D)
    (cold : ∀w∈pre.map Prod.fst,∀l : Fin k,j.val≤l.val→freezer w≠some (c.group l))
    (entry : h∈(tracedStart colors guard).support) (fields : tab∈(independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)).support)
    (previous : s∈(physicalRequests c guard D id tab pre (h,G.records)).support)
    (used : u∈(dates D m (c.prefixRates j)).support) :
    let table:=patchField tab j u
    let train:=trainRequests g q den N
    let rest:=train++[(.freeze g N,.boundary)]++late
    z∈((physicalRequests c guard D id table rest s).bind (finishMaster c guard D id table)).support →
      z∈(masterLaw c colors guard (pre++rest) G id D).support ∧ z.1=table ∧
      ∃v : GroupVisit G c colors guard id pre late g q den N z, v.start=s := by
  intro table train rest done
  have same (e : Fin m) (l : Fin k) (lt : l.val<j.val) : table e l=tab e l:=by
    have neq : l≠j:=fun eq=>Nat.lt_irrefl j.val (eq ▸ lt)
    simp [table,patchField,transposeTable,Function.update_of_ne neq]
  have prior : s∈(physicalRequests c guard D id table pre (h,G.records)).support:=by
    change s∈(stateBefore (fun x=>id x.edge) (fun w h xs=>staticCell c guard D id table w (PMF.pure h) xs) pre h G.records).support
    rw [cutoff_past_law c guard D j.val id table tab same pre cold h (initial_ready colors guard G j.val h entry).1 G.records]
    exact previous
  have sched:=done
  simp only [rest,requests_append,PMF.bind_bind] at sched
  obtain ⟨mid,trained,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp sched
  obtain ⟨out,installed,final⟩:=(PMF.mem_support_bind_iff _ _ _).mp tail
  have marked:=(journal_eof G c guard id table late out z final).1
  refine ⟨?_,marked,⟨⟨h,s,mid,out,entry,marked.symm ▸ prior,marked.symm ▸ trained,marked.symm ▸ installed,marked.symm ▸ final⟩,rfl⟩⟩
  apply (PMF.mem_support_bind_iff _ _ _).mpr
  refine ⟨table,patch_support c tab j u fields used,(PMF.mem_support_bind_iff _ _ _).mpr ⟨h,entry,?_⟩⟩
  rw [requests_append,PMF.bind_bind]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨s,prior,done⟩

theorem grouped_cold {W O I : ℕ} {τ : ℚ} (a : ProgramRecipe O I W τ) (unit : Record n→ℕ) (j : Fin a.K) :
    let c:=a.code (cap:=cap) unit
    let g:=c.group j
    ∀w∈(a.initialPart g).map Prod.fst,∀l : Fin a.K,j.val≤l.val→freezer w≠some (c.group l) := by
  intro c g w hw l bound eq
  have lt:=a.earlier_owner g w hw
  have order : g.val≤(c.group l).val:=Nat.mul_le_mul_right _ (Nat.div_le_div_right bound)
  cases w <;> simp only [freezer,reduceCtorEq,Option.some.injEq] at eq
  subst_vars;exact (Nat.not_lt_of_ge order) lt

end MatchingPTAS.CausalCall
