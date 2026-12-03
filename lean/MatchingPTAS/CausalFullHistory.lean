import MatchingPTAS.CausalSlotJournal

/-! All public color rows, every replayed reference label, and every physical
same-edge vote are records of one joint execution. Erasing them recovers
the ordinary guarded program. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources
variable {n k cap b : ℕ}

structure PhysicalEvent (n k cap b : ℕ) where
  step : Op (Window k) (Record n)
  replay : List (Record n)
  votes : Option (Vector Bool k)
  before : Option (Frame n k cap b)
  afterFrame : Option (Frame n k cap b)

structure FullHistory (n k cap b : ℕ) where
  colors : Vector (Finset (Fin n)) b
  current : Option (Frame n k cap b)
  reverseEvents : List (PhysicalEvent n k cap b)

def recordEvent (h : FullHistory n k cap b) (op : Op (Window k) (Record n)) (hits : List (Record n))
    (votes : Option (Vector Bool k)) (afterFrame : Option (Frame n k cap b)) : FullHistory n k cap b :=
  ⟨h.colors,afterFrame,⟨op,hits,votes,h.current,afterFrame⟩::h.reverseEvents⟩

def tracedEntry (c : CopyCode n k cap b) (w : Window k) (s : Frame n k cap b) :
    PMF (List (Record n) × Frame n k cap b) :=
  match w with
  | .mark g=>(replayCoins (c.originalRate g) (visible c s g)).map (fun xs=>
      (xs,{s with censors:=s.censors.set g.val (killedBy xs)}))
  | .reference g i=>
    let unseen:=(visible c s g).filter (surviving s.censors[g.val])
    (replayCoins (c.referenceRate g i) unseen).map (fun xs=>
      (xs,{s with scratch:=groupMap c g s.scratch (fun _ prior=>replaySlot prior xs)}))
  | .candidates _ _ | .degrees _ _ | .close _ _ | .freeze _ _=>(enterWindow c w s).map (fun st=>([],st))

theorem traced_entry_project (c : CopyCode n k cap b) (w : Window k) (s : Frame n k cap b) :
    (tracedEntry c w s).map Prod.snd=enterWindow c w s := by
  cases w with
  | mark g | reference g i=>rw [tracedEntry,PMF.map_comp];rfl
  | candidates g i | degrees g i | close g i | freeze g i=>
    rw [tracedEntry,PMF.map_comp];apply PMF.map_id

def tracedOp (c : CopyCode n k cap b) (guard : Frame n k cap b → Bool) (op : Op (Window k) (Record n))
    (h : FullHistory n k cap b) : PMF (FullHistory n k cap b) :=
  match h.current with
  | none=>PMF.pure (recordEvent h op [] none none)
  | some f=>match op with
    | .boundary w=>(tracedEntry c w f).map (fun p=>recordEvent h op p.1 none (if guard p.2 then some p.2 else none))
    | .arrival w x=>(voteSet (c.candidate f.colors) c.prefixRates f.policies x).map (fun bits=>
      let s:=applyPhysical c w f bits x
      recordEvent h op [] (some bits) (if guard s then some s else none))

theorem traced_op_project (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (op : Op (Window k) (Record n)) (h : FullHistory n k cap b) :
    (tracedOp c guard op h).map FullHistory.current=opStep (copyProgram c colors guard) op h.current := by
  cases old : h.current with
  | none=>cases op <;> simp [tracedOp,old,opStep,copyProgram,recordEvent,PMF.pure_map]
  | some f=>
    cases op with
    | boundary w=>
      simp only [tracedOp,old,PMF.map_comp,opStep,copyProgram]
      rw [←traced_entry_project c w f,PMF.map_comp]
      rfl
    | arrival w x=>
      simp only [tracedOp,old,PMF.map_comp,opStep,copyProgram,offerWindow]
      rfl

def tracedStart (colors : PMF (Vector (Finset (Fin n)) b)) (guard : Frame n k cap b → Bool) :
    PMF (FullHistory n k cap b) :=
  colors.map (fun χ=>⟨χ,if guard (emptyFrame χ) then some (emptyFrame χ) else none,[]⟩)

theorem traced_start_project (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) :
    (tracedStart colors guard).map FullHistory.current=(copyProgram c colors guard).start := by
  rw [tracedStart,PMF.map_comp];rfl

def tracedOps (c : CopyCode n k cap b) (guard : Frame n k cap b → Bool) (q : PMF (FullHistory n k cap b)) :
    List (Op (Window k) (Record n)) → PMF (FullHistory n k cap b)
  | []=>q
  | op::ops=>tracedOps c guard (q.bind (tracedOp c guard op)) ops

theorem traced_ops_project (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (p : PMF (FullHistory n k cap b)) (ops : List (Op (Window k) (Record n))) :
    (tracedOps c guard p ops).map FullHistory.current=
      evalOps (copyProgram c colors guard) (p.map FullHistory.current) ops := by
  induction ops generalizing p with
  | nil=>rfl
  | cons op ops ih=>
    rw [tracedOps,ih,PMF.map_bind]
    simp_rw [traced_op_project c colors]
    cases op <;> simp [evalOps,PMF.bind_map,Function.comp_def,opStep]

end MatchingPTAS.CausalCall
