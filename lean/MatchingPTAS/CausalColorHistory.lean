import MatchingPTAS.CausalUnusedColors
import MatchingPTAS.CausalBoundaryFields
import MatchingPTAS.ResourceGuardLaw

/-! Replacing public color rows throughout a physical journal preserves
the record-level transition kernel whenever its live callbacks agree on
the rows that this transition reads. Private edge tickets stay fixed. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
variable {n k cap b : ℕ}

def eventColors (χ : Vector (Finset (Fin n)) b) (e : PhysicalEvent n k cap b) :=
  {e with before:=e.before.map (recolor χ),afterFrame:=e.afterFrame.map (recolor χ)}

def historyColors (χ : Vector (Finset (Fin n)) b) (h : FullHistory n k cap b) : FullHistory n k cap b :=
  ⟨χ,h.current.map (recolor χ),h.reverseEvents.map (eventColors χ)⟩

theorem history_record (χ : Vector (Finset (Fin n)) b) (h : FullHistory n k cap b) op xs vote dst :
    historyColors χ (recordEvent h op xs vote dst)=recordEvent (historyColors χ h) op xs vote (dst.map (recolor χ)) := rfl

theorem guarded_color (χ : Vector (Finset (Fin n)) b) (f : Frame n k cap b) :
    (if shapeGuard f then some f else none).map (recolor χ)=
      (if shapeGuard (recolor χ f) then some (recolor χ f) else none) := by
  change _=if shapeGuard f then _ else _
  cases shapeGuard f <;> rfl

theorem recolor_replay (c : CopyCode n k cap b) (w : Window k) (s : Frame n k cap b)
    (χ : Vector (Finset (Fin n)) b) (reads : entryReads c s χ w) :
    (tracedEntry c w s).map (fun p=>(p.1,recolor χ p.2))=tracedEntry c w (recolor χ s) := by
  cases w with
  | mark g | reference g i=>rw [tracedEntry,PMF.map_comp];rfl
  | candidates g i | degrees g i | close g i | freeze g i=>
    simp only [tracedEntry,←entry_recolor c _ s χ reads,PMF.map_comp];rfl

theorem recolor_boundary (c : CopyCode n k cap b) (w : Window k) (h : FullHistory n k cap b)
    (χ : Vector (Finset (Fin n)) b) (read : ∀s,h.current=some s→entryReads c s χ w) :
    (tracedOp c shapeGuard (.boundary w) h).map (historyColors χ)=
      tracedOp c shapeGuard (.boundary w) (historyColors χ h) := by
  have curr : (historyColors χ h).current=h.current.map (recolor χ):=rfl
  cases old : h.current with
  | none=>simp only [tracedOp,curr,old,Option.map_none,PMF.pure_map,history_record]
  | some s=>
    simp only [tracedOp,curr,old,Option.map_some,←recolor_replay c w s χ (read s old),PMF.map_comp]
    congr 1;funext z
    simp only [Function.comp_apply,history_record,guarded_color]

theorem fixed_votes_recolor (c : CopyCode n k cap b) (s : Frame n k cap b) (χ : Vector (Finset (Fin n)) b)
    (x : Record n) (coins : Fin k→Bool) (old : ∀j,s.policies[j.val]≠none → ∀bits,c.candidate s.colors j bits x=c.candidate χ j bits x) :
    voteBits (c.candidate s.colors) s.policies x coins=voteBits (c.candidate χ) s.policies x coins := by
  have one (u : Vector Bool k) (j : Fin k) : ticketStep (c.candidate s.colors) s.policies x j u (coins j)=
      ticketStep (c.candidate χ) s.policies x j u (coins j) := by
    cases on : s.policies[j.val] with
    | none=>simp [ticketStep,on]
    | some a=>simp only [ticketStep,on,Option.isSome_some,Bool.true_and,old j (by simp [on])]
  unfold voteBits
  simp_rw [one]

theorem recolor_arrival (c : CopyCode n k cap b) (D : ℕ) (w : Option (Window k)) (x : Record n) (t : EdgeTicket k D)
    (h : FullHistory n k cap b) (χ : Vector (Finset (Fin n)) b)
    (old : ∀s,h.current=some s→∀j,s.policies[j.val]≠none→∀bits,c.candidate s.colors j bits x=c.candidate χ j bits x)
    (read : ∀s,h.current=some s→ groupReads c s χ x w) :
    (ticketArrival c shapeGuard D (.arrival w x) h t).map (historyColors χ)=
      ticketArrival c shapeGuard D (.arrival w x) (historyColors χ h) t := by
  have curr : (historyColors χ h).current=h.current.map (recolor χ):=rfl
  cases on : h.current with
  | none=>simp only [ticketArrival,curr,on,Option.map_none,PMF.pure_map,history_record]
  | some s=>
    simp only [ticketArrival,curr,on,Option.map_some,PMF.pure_map,history_record,guarded_color]
    have eq:=fixed_votes_recolor c s χ x (fun j=>takeField D s.policies x j (t j)) (old s on)
    let b:=voteBits (c.candidate χ) s.policies x (fun j=>takeField D s.policies x j (t j))
    rw [eq]
    change PMF.pure (recordEvent (historyColors χ h) _ [] (some b)
      (if shapeGuard (recolor χ (applyPhysical c w s b x)) then some (recolor χ (applyPhysical c w s b x)) else none))=_
    rw [physical_recolor c w s χ b x (read s on)]
    rfl

end MatchingPTAS.CausalCall
