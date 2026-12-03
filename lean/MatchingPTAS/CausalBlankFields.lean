import MatchingPTAS.CausalProspectiveRows

/-! Varying the immutable fields of rules which have not yet frozen
cannot change any earlier physical snapshot, recorded vote or replay.
This permits their deferred exposure after the current numerical training. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
open scoped Classical
variable {n k cap b m : ℕ}

def blank (cutFrom : ℕ) (h : FullHistory n k cap b) :=
  ∀v,h.current=some v → ∀j : Fin k,cutFrom≤j.val → v.policies[j.val]=none

def noLaterActivation (c : CopyCode n k cap b) (cutFrom : ℕ) : Op (Window k) (Record n)→Prop
  | .boundary w=>∀j : Fin k,cutFrom≤j.val → freezer w≠some (c.group j)
  | _=>True

theorem blank_entry (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (cutFrom : ℕ)
    (w : Window k) (h y : FullHistory n k cap b) (old : blank cutFrom h)
    (later : noLaterActivation c cutFrom (.boundary w)) (possible : y∈(tracedOp c ok (.boundary w) h).support) :
    blank cutFrom y := by
  intro next hn j after
  have proj : y.current∈(opStep (copyProgram c (PMF.pure h.colors) ok) (.boundary w) h.current).support := by
    rw [←traced_op_project];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,possible,rfl⟩
  rw [hn] at proj
  cases start : h.current with
  | none=>simp [start,opStep,copyProgram] at proj
  | some s=>
    rw [start] at proj
    obtain ⟨f,go,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp proj
    by_cases pass : ok f <;> simp [pass] at eq
    subst f
    rw [other_policies c w s next go j (later j after),old s start j after]

theorem blank_record (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D cutFrom : ℕ)
    (w : Option (Window k)) (x : Record n) (h y : FullHistory n k cap b) (old : blank cutFrom h)
    (row : EdgeTicket k D) (possible : y∈(ticketArrival c ok D (.arrival w x) h row).support) : blank cutFrom y := by
  intro next hn j after
  cases start : h.current with
  | none=>simp [ticketArrival,start] at possible;subst y;simp [recordEvent] at hn
  | some s=>
    let t:=fun i=>takeField D s.policies x i (row i)
    let z:=voteBits (c.candidate s.colors) s.policies x t
    let f:=applyPhysical c w s z x
    have eq : y=recordEvent h (.arrival w x) [] (some z) (if ok f then some f else none):=
      by simpa only [ticketArrival,start,PMF.mem_support_pure_iff] using possible
    subst y
    change (if ok f then some f else none)=some next at hn
    by_cases pass : ok f <;> simp [pass] at hn
    subst next
    rw [show f.policies=s.policies from (freeze_fields c w s z x).2,old s start j after]

private theorem policy_blind (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D cutFrom : ℕ)
    (w : Option (Window k)) (x : Record n) (h : FullHistory n k cap b) (old : blank cutFrom h)
    (a b : EdgeTicket k D) (same : ∀j : Fin k,j.val<cutFrom → a j=b j) :
    ticketArrival c ok D (.arrival w x) h a=ticketArrival c ok D (.arrival w x) h b := by
  cases start : h.current with
  | none=>simp [ticketArrival,start]
  | some s=>
    have equal:=untrained_tickets_irrelevant (c.candidate s.colors) s.policies cutFrom (old s start)
      (fun j=>takeField D s.policies x j (a j)) (fun j=>takeField D s.policies x j (b j))
      (fun j early=>by rw [same j early]) x
    simp only [ticketArrival,start,equal]

theorem future_fields_blind (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D cutFrom : ℕ)
    (id : Edge n ↪ Fin m) (t u : Fin m→EdgeTicket k D) (same : ∀e j,j.val<cutFrom → t e j=u e j)
    (ops : List (Op (Window k) (Record n))) (later : ∀op∈ops,noLaterActivation c cutFrom op)
    (h : FullHistory n k cap b) (old : blank cutFrom h) :
    fixedOps (tracedOp c ok) (ticketArrival c ok D) t (ops.map (keyOp id)) h =
      fixedOps (tracedOp c ok) (ticketArrival c ok D) u (ops.map (keyOp id)) h := by
  induction ops generalizing h with
  | nil=>rfl
  | cons head ops ih=>
    have valid (x) (hx : x∈ops) :=later x (List.mem_cons_of_mem _ hx)
    cases head with
    | boundary w=>
      change (tracedOp c ok (.boundary w) h).bind _=(tracedOp c ok (.boundary w) h).bind _
      apply PMF.ext;intro out
      rw [PMF.bind_apply,PMF.bind_apply]
      apply tsum_congr;intro y
      by_cases yes : y∈(tracedOp c ok (.boundary w) h).support
      · rw [ih valid y (blank_entry c ok cutFrom w h y old (later _ List.mem_cons_self) yes)]
      · simp [((tracedOp c ok (.boundary w) h).apply_eq_zero_iff y).mpr yes]
    | arrival w x=>
      change (ticketArrival c ok D (.arrival w x) h (t (id x.edge))).bind _ =
        (ticketArrival c ok D (.arrival w x) h (u (id x.edge))).bind _
      rw [policy_blind c ok D cutFrom w x h old _ _ (same (id x.edge))]
      apply PMF.ext;intro out
      rw [PMF.bind_apply,PMF.bind_apply]
      apply tsum_congr;intro y
      by_cases yes : y∈(ticketArrival c ok D (.arrival w x) h (u (id x.edge))).support
      · rw [ih valid y (blank_record c ok D cutFrom w x h y old _ yes)]
      · simp [((ticketArrival c ok D (.arrival w x) h (u (id x.edge))).apply_eq_zero_iff y).mpr yes]

end MatchingPTAS.CausalCall
