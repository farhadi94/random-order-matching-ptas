import MatchingPTAS.CausalDeferredRows
import MatchingPTAS.CausalOriginalHistory

/-! Execute the full physical record-and-replay trace using an immutable
private row at each original edge. Stamps are bounded by the largest
freeze index in the finite program. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources
open scoped Classical
variable {n k cap b m : ℕ}

def boundedHistory (D : ℕ) (h : FullHistory n k cap b) :=
  ∀f,h.current=some f → ∀j : Fin k,∀d,f.policies[j.val]=some d → d.stages≤D

def withinStage (D : ℕ) : Op (Window k) (Record n) → Prop
  | .boundary (.freeze _ i)=>i≤D
  | _=>True

private theorem frozen_stage (s : WorkSlot n cap) (i : ℕ) (f : Departure n) (selected : frozenStatus s i=some f) :
    f.stages=i := by
  cases s <;> simp [frozenStatus] at selected
  subst f;rfl

private theorem bounded_entry (c : CopyCode n k cap b) (w : Window k) (D : ℕ) (s t : Frame n k cap b)
    (ok : withinStage (n:=n) D (.boundary w)) (old : ∀j : Fin k,∀d,s.policies[j.val]=some d → d.stages≤D)
    (taken : t∈(enterWindow c w s).support) (j : Fin k) (d : Departure n) (someD : t.policies[j.val]=some d) :
    d.stages≤D := by
  by_cases changeRule : freezer w=some (c.group j)
  · cases w with
    | mark g | reference g i | candidates g i | degrees g i | close g i=>simp [freezer] at changeRule
    | freeze g i=>
      have eq : g=c.group j:=Option.some.inj changeRule
      simp only [enterWindow,PMF.mem_support_pure_iff] at taken
      subst t
      simp only [groupMap_at,eq,if_true] at someD
      exact (frozen_stage _ _ _ someD) ▸ ok
  · exact old j d ((other_policies c w s t taken j changeRule) ▸ someD)

theorem preserved_stamp_bound (c : CopyCode n k cap b) (guard : Frame n k cap b → Bool) (D : ℕ)
    (op : Op (Window k) (Record n)) (h t : FullHistory n k cap b) (ok : withinStage D op)
    (before : boundedHistory D h) (next : t∈(tracedOp c guard op h).support) : boundedHistory D t := by
  intro f live j d someD
  have seen : t.current∈(opStep (copyProgram c (PMF.pure h.colors) guard) op h.current).support := by
    rw [←traced_op_project];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨t,next,rfl⟩
  rw [live] at seen
  cases old : h.current with
  | none=>rw [old] at seen;cases op <;> simp [opStep,copyProgram] at seen
  | some s=>
    rw [old] at seen
    cases op with
    | boundary w=>
      obtain ⟨f',hf,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp seen
      by_cases good : guard f' <;> simp [good] at eq
      subst f'
      exact bounded_entry c w D s f ok (before s old) hf j d someD
    | arrival w x=>
      obtain ⟨u,hu,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp seen
      by_cases good : guard u <;> simp [good] at eq
      subst u
      obtain ⟨bits,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hu
      exact before s old j d ((freeze_fields c w s bits x).2 ▸ someD)

abbrev EdgeTicket (k D : ℕ) := Fin k → Fin (D+2) → Bool

def ticketArrival (c : CopyCode n k cap b) (guard : Frame n k cap b → Bool) (D : ℕ)
    (op : Op (Window k) (Record n)) (h : FullHistory n k cap b) (t : EdgeTicket k D) : PMF (FullHistory n k cap b) :=
  match op with
  | .boundary _=>tracedOp c guard op h
  | .arrival w x=>match h.current with
    | none=>PMF.pure (recordEvent h op [] none none)
    | some f=>
      let bits:=voteBits (c.candidate f.colors) f.policies x (fun j=>takeField D f.policies x j (t j))
      let out:=applyPhysical c w f bits x
      PMF.pure (recordEvent h op [] (some bits) (if guard out then some out else none))

theorem ticket_arrival_law (c : CopyCode n k cap b) (guard : Frame n k cap b → Bool) (D : ℕ)
    (w : Option (Window k)) (x : Record n) (h : FullHistory n k cap b) (before : boundedHistory D h) :
    (fieldsFor D c.prefixRates).bind (ticketArrival c guard D (.arrival w x) h)=tracedOp c guard (.arrival w x) h := by
  cases state : h.current with
  | none=>
    have eq (z) : ticketArrival c guard D (.arrival w x) h z=PMF.pure (recordEvent h (.arrival w x) [] none none) := by simp [ticketArrival,state]
    rw [funext eq,PMF.bind_const]
    simp [tracedOp,state]
  | some f=>
    simp only [tracedOp,state]
    rw [←immutable_record_vote D _ c.prefixRates f.policies x (before f state),PMF.map_comp]
    unfold PMF.map
    congr 1;funext t;simp [ticketArrival,state,Function.comp_def]

def keyOp (id : Edge n → Fin m) (op : Op (Window k) (Record n)) : RandomOp (Op (Window k) (Record n)) m :=
  match op with | .boundary _=>.boundary op | .arrival _ x=>.arrival (id x.edge) op

private theorem traced_move {α : Type} (c : CopyCode n k cap b) (guard : Frame n k cap b → Bool)
    (p : PMF α) (s : α → PMF (FullHistory n k cap b)) (ops : List (Op (Window k) (Record n))) :
    tracedOps c guard (p.bind s) ops=p.bind (fun x=>tracedOps c guard (s x) ops) := by
  induction ops generalizing s with
  | nil=>rfl
  | cons op ops ih=>simp only [tracedOps,PMF.bind_bind];exact ih _

private theorem next_trace (c : CopyCode n k cap b) (guard : Frame n k cap b → Bool)
    (h : FullHistory n k cap b) (op : Op (Window k) (Record n)) (ops : List (Op (Window k) (Record n))) :
    tracedOps c guard (PMF.pure h) (op::ops)=(tracedOp c guard op h).bind (fun h'=>tracedOps c guard (PMF.pure h') ops) := by
  rw [tracedOps,PMF.pure_bind,←traced_move,PMF.bind_pure]

private theorem bind_supported {α γ : Type} (q : PMF α) (f g : α → PMF γ)
    (same : ∀x∈q.support,f x=g x) : q.bind f=q.bind g := by
  ext y;simp only [PMF.bind_apply];apply tsum_congr;intro x
  by_cases h : x∈q.support
  · rw [same _ h]
  · simp [(q.apply_eq_zero_iff _).mpr h]

theorem physical_deferred (c : CopyCode n k cap b) (guard : Frame n k cap b → Bool) (D : ℕ) (id : Edge n → Fin m)
    (ops : List (Op (Window k) (Record n))) (h : FullHistory n k cap b) (bounds : ∀u∈ops,withinStage D u)
    (before : boundedHistory D h) (unique : (rowKeys (ops.map (keyOp id))).Nodup) :
    (independentFields (fun _ : Fin m=>fieldsFor D c.prefixRates)).bind
      (fun table=>fixedOps (tracedOp c guard) (ticketArrival c guard D) table (ops.map (keyOp id)) h)=
      tracedOps c guard (PMF.pure h) ops := by
  rw [immutable_original_rows _ _ _ _ unique]
  clear unique
  induction ops generalizing h with
  | nil=>rfl
  | cons op ops ih=>
    rw [next_trace]
    have keep:=fun h' (hp : h'∈(tracedOp c guard op h).support)=>
      ih h' (fun u hu=>bounds _ (List.mem_cons_of_mem _ hu))
        (preserved_stamp_bound c guard D op h h' (bounds _ List.mem_cons_self) before hp)
    cases op with
    | boundary w=>
      exact bind_supported _ _ _ keep
    | arrival w x=>
      simp only [List.map_cons,keyOp,randomOps]
      rw [←PMF.bind_bind,ticket_arrival_law c guard D w x h before]
      exact bind_supported _ _ _ keep

end MatchingPTAS.CausalCall
