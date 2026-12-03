import MatchingPTAS.CausalPriceSchedule

/-! The inactive price group's actual physical scratch has its initial
arrays through every earlier window. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources SamplingDriver
open scoped Classical
variable {n k cap b m : ℕ}

def untouched (g : Fin k) : Op (Window k) (Record n)→Prop
  | .boundary w | .arrival (some w) _=>groupOfWindow w≠g
  | .arrival none _=>True

def idleScratch (j : Fin k) (h : FullHistory n k cap b) :=
  ∀s,h.current=some s→s.scratch[j.val]=.frozen (initial n)

private theorem other_scratch (c : CopyCode n k cap b) (j : Fin k) (w : Window k) (s v : Frame n k cap b)
    (other : groupOfWindow w≠c.group j) (step : v∈(enterWindow c w s).support) :
    v.scratch[j.val]=s.scratch[j.val] := by
  cases w with
  | mark g | reference g i=>
    obtain ⟨_,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp step
    first | rfl | (change g≠c.group j at other;simp [other.symm])
  | candidates g i | degrees g i | close g i | freeze g i=>
    simp only [enterWindow,PMF.mem_support_pure_iff] at step
    subst v;change g≠c.group j at other;simp [other.symm]

private theorem other_offer (c : CopyCode n k cap b) (j : Fin k) (w : Option (Window k)) (s : Frame n k cap b)
    (bits : Vector Bool k) (x : Record n) (other : untouched (c.group j) (.arrival w x)) :
    (applyPhysical c w s bits x).scratch[j.val]=s.scratch[j.val] := by
  cases w with
  | none=>rfl
  | some w=>
    cases w with
    | mark g=>simp only [applyPhysical];split <;> rfl
    | close g i | freeze g i=>rfl
    | reference g i | candidates g i | degrees g i=>change g≠c.group j at other;simp [applyPhysical,other.symm]

theorem scratch_path (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n↪Fin m)
    (tab : Fin m→EdgeTicket k D) (j : Fin k) (ops : List (Op (Window k) (Record n)))
    (earlier : ∀o∈ops,untouched (c.group j) o) (h out : FullHistory n k cap b) (init : idleScratch j h)
    (atEnd : out∈(fixedOps (tracedOp c guard) (ticketArrival c guard D) tab (ops.map (keyOp id)) h).support) :
    idleScratch j out := by
  induction ops generalizing h with
  | nil=>simp [fixedOps] at atEnd;subst out;exact init
  | cons op ops ih=>
    have after (o) (ho : o∈ops):=earlier o (List.mem_cons_of_mem _ ho)
    cases op with
    | boundary w=>
      obtain ⟨v,hv,rest⟩:=(PMF.mem_support_bind_iff _ _ _).mp atEnd
      apply ih after v _ rest
      intro f hf
      have phys : v.current∈(opStep (copyProgram c (PMF.pure h.colors) guard) (.boundary w) h.current).support:=by
        rw [←traced_op_project];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨v,hv,rfl⟩
      rw [hf] at phys
      cases old : h.current with
      | none=>simp [old,opStep,copyProgram] at phys
      | some s=>
        rw [old] at phys
        obtain ⟨f',legal,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp phys
        by_cases pass : guard f' <;> simp [pass] at eq
        subst f';exact (other_scratch c j w s f (earlier _ List.mem_cons_self) legal).trans (init s old)
    | arrival w x=>
      obtain ⟨v,hv,rest⟩:=(PMF.mem_support_bind_iff _ _ _).mp atEnd
      apply ih after v _ rest
      intro f hf
      cases old : h.current with
      | none=>simp [ticketArrival,old] at hv;subst v;contradiction
      | some s=>
        let bits:=promisedVotes c s D id tab x
        let next:=applyPhysical c w s bits x
        have eq : v=recordEvent h (.arrival w x) [] (some bits) (if guard next then some next else none):=
          by simpa only [ticketArrival,old,PMF.mem_support_pure_iff,next,bits,promisedVotes] using hv
        subst v
        change (if guard next then some next else none)=some f at hf
        by_cases pass : guard next <;> simp [pass] at hf
        subst f;exact (other_offer c j w s bits x (earlier _ List.mem_cons_self)).trans (init s old)

theorem calendar_untouched (id : Edge n↪Fin m) (ss : List (Window k×Request)) (g : Fin k)
    (before : ∀w∈ss.map Prod.fst,groupOfWindow w≠g) (U : Finset (Record n))
    (r) (go : r∈(prefixTape id ss U).support) : ∀op∈r.1,untouched g op := by
  induction ss generalizing r U with
  | nil=>simp [prefixTape] at go;subst r;simp
  | cons u ss ih=>
    obtain ⟨w,q⟩:=u
    obtain ⟨_,_,step⟩:=(PMF.mem_support_bind_iff _ _ _).mp go
    obtain ⟨ys,_,rem⟩:=(PMF.mem_support_bind_iff _ _ _).mp step
    obtain ⟨z,hz,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp rem
    intro op present;rcases List.mem_append.mp present with first|later
    · rcases List.mem_cons.mp first with rfl|hit
      · exact before w List.mem_cons_self
      · obtain ⟨x,_,rfl⟩:=List.mem_map.mp hit;exact before w List.mem_cons_self
    · exact ih (fun a ha=>before a (List.mem_cons_of_mem _ ha)) _ z hz op later

theorem ready_scratch (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (j : Fin k) (ss : List (Window k×Request)) (before : ∀w∈ss.map Prod.fst,groupOfWindow w≠c.group j)
    (s : FullHistory n k cap b) (seen : s∈(tracedStart colors guard).support) (G : GraphInput n)
    (out : Position n k cap b) (exec : out∈(physicalRequests c guard D id tab ss (s,G.records)).support) :
    idleScratch j out.1 := by
  have init : idleScratch j s:=by
    obtain ⟨χ,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp seen
    intro f hf;by_cases yes : guard (emptyFrame (k:=k) (cap:=cap) χ) <;> simp [yes] at hf
    subst f;simp [emptyFrame,initial]
  rw [physicalRequests,prefix_ops_fixed] at exec
  obtain ⟨r,hr,visit⟩:=(PMF.mem_support_bind_iff _ _ _).mp exec
  obtain ⟨f,hf,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp visit
  exact scratch_path c guard D id tab j r.1 (calendar_untouched id ss (c.group j) before G.records r hr) s f init
    (by simpa only [staticRun,PMF.pure_bind] using hf)

end MatchingPTAS.CausalCall
