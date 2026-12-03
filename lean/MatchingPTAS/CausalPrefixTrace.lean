import MatchingPTAS.CausalTraceSamples
import MatchingPTAS.CausalFixedClocks

/-! The comparison prefix in the proof is exactly the physical sequence
of records consumed by quota windows, including runs that later abort. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources UnknownLength Finset
variable {n k b cap : ℕ} {J X : Type}

def occupied {J X : Type} : Op J X→List X
  | .arrival (some _) x=>[x]
  | _=>[]

def entered : List (J×ℕ)→List X→List X
  | [],_=>[]
  | (_,t)::rest,xs=>(xs.take t)++entered rest (xs.drop t)

private theorem occupied_map (j : Option J) (xs : List X) :
    (xs.map (.arrival j)).flatMap occupied=(if j.isSome then xs else []) := by
  cases j <;> induction xs <;> simp_all [occupied]

theorem occupied_blocks (p : List (J×ℕ)) (xs : List X) :
    (blockTrace p xs).flatMap occupied=entered p xs := by
  induction p generalizing xs with
  | nil=>simp [blockTrace,entered,occupied_map]
  | cons h t ih=>rcases h with ⟨j,w⟩;simp only [blockTrace,entered,List.flatMap_cons,occupied,List.nil_append,List.flatMap_append,occupied_map,Option.isSome_some,if_true,ih]

def logged (h : FullHistory n k cap b) := h.reverseEvents.reverse.map PhysicalEvent.step

private theorem logged_one (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool)
    (op : Op (Window k) (Record n)) (h out : FullHistory n k cap b) (possible : out∈(tracedOp c ok op h).support) :
    logged out=logged h++[op] := by
  have record (hits votes next) : logged (recordEvent h op hits votes next)=logged h++[op] := by
    simp [logged,recordEvent]
  cases e : h.current with
  | none=>
    have eq : out=recordEvent h op [] none none := by simpa [tracedOp,e] using possible
    exact eq ▸ record _ _ _
  | some st=>
    cases op with
    | boundary w=>
      obtain ⟨z,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp (show out∈(PMF.map _ _).support from by simpa only [tracedOp,e] using possible)
      exact record _ _ _
    | arrival w x=>
      obtain ⟨z,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp (show out∈(PMF.map _ _).support from by simpa only [tracedOp,e] using possible)
      exact record _ _ _

theorem logged_trace (c : CopyCode n k cap b) (ok : Frame n k cap b→Bool)
    (q : PMF (FullHistory n k cap b)) (prior ops : List (Op (Window k) (Record n)))
    (start : ∀h∈q.support,logged h=prior) (out) (live : out∈(tracedOps c ok q ops).support) :
    logged out=prior++ops := by
  induction ops generalizing q prior with
  | nil=>simpa using start out live
  | cons op ops ih=>
    rw [←List.singleton_append (l:=ops) (x:=op),←List.append_assoc]
    apply ih (q.bind (tracedOp c ok op)) (prior++[op]) _ live
    intro step reached
    obtain ⟨h,hh,can⟩:=(PMF.mem_support_bind_iff _ _ _).mp reached
    rw [logged_one c ok op h step can,start h hh]

theorem history_prefix (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (ok : Frame n k cap b→Bool) (p : List (Window k×ℕ)) (xs : List (Record n))
    (h : FullHistory n k cap b) (live : h∈(tracedOps c ok (tracedStart colors ok) (blockTrace p xs)).support) :
    (h.reverseEvents.reverse.flatMap trainingRows)=entered p xs := by
  have logs:=logged_trace c ok (tracedStart colors ok) [] (blockTrace p xs) (by
    intro f hf;obtain ⟨z,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp hf;rfl) h live
  have same (e : PhysicalEvent n k cap b) : trainingRows e=occupied e.step := by
    cases e with | mk op _ _ _ _=>cases op with
      | boundary=>rfl
      | arrival j x=>cases j <;> rfl
  rw [show h.reverseEvents.reverse.flatMap trainingRows=(logged h).flatMap occupied by
    simp only [logged,List.flatMap_map];exact congrArg (fun f=>h.reverseEvents.reverse.flatMap f) (funext same)]
  rw [logs,List.nil_append];exact occupied_blocks p xs

end MatchingPTAS.CausalCall
