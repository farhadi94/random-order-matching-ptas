import MatchingPTAS.CausalBlankFields

noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
open scoped Classical
variable {n k cap b m : ℕ}

private theorem stillBlankEntry (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (cutFrom : ℕ)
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

private theorem stillBlankOffer (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D cutFrom : ℕ)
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

theorem before_activation (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool) (D cut : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (ops : List (Op (Window k) (Record n)))
    (cold : ∀op∈ops,noLaterActivation c cut op) (h out : FullHistory n k cap b) (old : blank cut h)
    (go : out∈(fixedOps (tracedOp c ok) (ticketArrival c ok D) t (ops.map (keyOp id)) h).support) : blank cut out := by
  induction ops generalizing h with
  | nil=>simp [fixedOps] at go;subst out;exact old
  | cons w ws ih=>
    have tail (op) (seen : op∈ws):=cold op (List.mem_cons_of_mem _ seen)
    cases w with
    | boundary w=>
      obtain ⟨v,hv,later⟩:=(PMF.mem_support_bind_iff _ _ _).mp go
      exact ih tail v (stillBlankEntry c ok cut w h v old (cold _ List.mem_cons_self) hv) later
    | arrival w x=>
      obtain ⟨v,hv,later⟩:=(PMF.mem_support_bind_iff _ _ _).mp go
      exact ih tail v (stillBlankOffer c ok D cut w x h v old _ hv) later

end MatchingPTAS.CausalCall
