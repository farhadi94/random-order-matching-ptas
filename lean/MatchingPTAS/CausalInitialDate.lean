import MatchingPTAS.CausalGroupTape

/-! The marking interval at the start of a price group uses a single
original-edge field, including replayed references, new references,
candidate arrivals discarded in this interval, and all other originals. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset EndpointSample SamplingDriver
open scoped NNReal Classical
variable {n k cap b m : ℕ}

def markOld (c : CopyCode n k cap b) (g : Fin k) (h : FullHistory n k cap b) : List (Record n) :=
  match h.current with | none=>[] | some s=>visible c s g

def markStart (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (g : Fin k)
    (h : FullHistory n k cap b) (xs : List (Record n)) : FullHistory n k cap b :=
  match h.current with
  | none=>recordEvent h (.boundary (.mark g)) [] none none
  | some f=>boundaryFrame c guard h (.mark g) xs (fromMark f g xs)

def givenMark (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (s : Position n k cap b)
    (z : Fin m→Bool) : PMF (Position n k cap b) :=
  let V:=markedSubset (fun (x : Record n)=>id x.edge) s.2 z
  let rows:=((markOld c g s.1).filter (fun x=>z (id x.edge))).reverse
  (orderKernel V).bind (fun xs=>(followingRows c guard D id tab (.mark g) (markStart c guard g s.1 rows) xs).map
    (fun h=>(h,s.2 \ V)))

theorem original_mark_law (G : GraphInput n) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (s : Position n k cap b) (valid : consumed G s)
    (q : ℚ) (ok : 0≤q ∧ q≤1) (p : ℝ≥0) (hp : p≤1) (cast : (q:ℝ)=(p:ℝ)) (rate : c.originalRate g=q) :
    physicalRequests c guard D id tab [(.mark g,.random q)] s=
      (independentFields (fun _ : Fin m=>sampleCoin p hp)).bind (givenMark c guard D id tab g s) := by
  let old:=markOld c g s.1
  let build:=markStart c guard g s.1
  have rewind : tracedOp c guard (.boundary (.mark g)) s.1=(replayCoins q old).map build:=by
    cases eq : s.1.current with
    | none=>simp [tracedOp,eq,old,markOld,replayCoins,PMF.pure_map,build,markStart]
    | some f=>
      rw [mark_action c guard g s.1 f eq,rate]
      have b : build=fun rows=>boundaryFrame c guard s.1 (.mark g) rows (fromMark f g rows):=by
        funext rows;simp [build,markStart,eq]
      simp [b,old,markOld,eq]
  have safe : (old.map Record.edge).Nodup ∧ ∀x∈old,∀y∈s.2,x.edge≠y.edge:=by
    cases eq : s.1.current with
    | none=>simp [old,markOld,eq]
    | some f=>simpa [old,markOld,eq] using actual_replay_sources c f g G s.2 valid.1 (valid.2 f eq) (fun _=>true)
  have cf : requestFraction (.random q)=q:=by simp [requestFraction,clippedChance,max_eq_right ok.1,min_eq_right ok.2]
  rw [←calibrated_coin q ok.1 ok.2 p hp cast]
  have h:=shared_window c guard D id tab (.mark g) q s.1 old s.2 build rewind safe.1 safe.2
    (fun f U=>PMF.pure (f,U))
  unfold givenMark
  simpa only [physicalRequests,stateBefore,cf,PMF.map,Function.comp_def,old,build] using h

theorem marked_training (G : GraphInput n) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (s : Position n k cap b) (valid : consumed G s)
    (q : ℚ) (ok : 0≤q ∧ q≤1) (p : ℝ≥0) (hp : p≤1) (cast : (q:ℝ)=(p:ℝ)) (rate : c.originalRate g=q)
    (t : ℕ→ℕ) (N : ℕ) (X : (Fin m→Bool)→TrainingTest n m) (same : ∀a,(X a).digits=t)
    (pos : ∀a i,0<(X a).digits i) (large : ∀i,i<N→2≤t i) (rates : ∀i,i<N→c.referenceRate g i=1/(t i:ℚ)) :
    let μ:=independentFields (fun _ : Fin m=>sampleCoin p hp)
    let mark:=givenMark c guard D id tab g s
    physicalRequests c guard D id tab ([(.mark g,.random q)]++groupStages g t N 0) s=μ.bind (fun a=>
      (trainingTapeLaw (X a) (pos a) N 0).bind (fun d=>(mark a).bind (givenTape (X a) c guard D id tab g N 0 d))) := by
  intro μ mark
  let raw:=physicalRequests c guard D id tab
  have step : raw [(.mark g,.random q)] s=μ.bind mark:=original_mark_law G c guard D id tab g s valid q ok p hp cast rate
  rw [requests_append]
  change (raw [(.mark g,.random q)] s).bind (raw (groupStages g t N 0))=_
  rw [step,PMF.bind_bind]
  apply supported_bind;intro a ha
  let kernel:=givenTape (X a) c guard D id tab g N 0
  let tape:=trainingTapeLaw (X a) (pos a) N 0
  rw [←PMF.bind_comm (mark a) tape (fun st d=>kernel d st)]
  apply supported_bind;intro st hs
  have marked : st∈(raw [(.mark g,.random q)] s).support:=step ▸ (PMF.mem_support_bind_iff _ _ _).mpr ⟨a,ha,hs⟩
  have good:=requests_valid G c guard D id tab _ s valid st marked
  have law:=actual_group_tape (X a) (pos a) G c guard D id tab g N 0 st good
    (fun i _ h=>by rw [same];exact large i (by omega))
    (fun i _ h=>by rw [same];exact rates i (by omega))
  rw [same a] at law
  exact law

end MatchingPTAS.CausalCall
