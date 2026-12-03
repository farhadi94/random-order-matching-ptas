import MatchingPTAS.CausalThreePhysical
import MatchingPTAS.CausalRemainingRows
import MatchingPTAS.SamplingExposureLaw

/-! Conditional distribution of the physical stages of one numbered test.
The calendar is driven by the acquisition proof's own chronological tape.
Within-window orders and every other slot's frame remain in the continuation. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources ClockHistory SamplingDriver Finset
open scoped Classical
variable {n k cap b m : ℕ}

abbrev Position (n k cap b : ℕ) := FullHistory n k cap b × Finset (Record n)

def consumed (G : GraphInput n) (s : Position n k cap b) : Prop :=
  s.2⊆G.records ∧ labelsIn (fun x=>x∈G.records \ s.2) s.1

def physicalRequests (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (ss : List (Window k×Request)) (s : Position n k cap b) :=
  stateBefore (fun x=>id x.edge) (fun w f xs=>staticCell c guard D id t w (PMF.pure f) xs) ss s.1 s.2

theorem requests_valid (G : GraphInput n) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (ss : List (Window k×Request)) (s : Position n k cap b)
    (valid : consumed G s) (u : Position n k cap b) (hu : u∈(physicalRequests c guard D id t ss s).support) :
    consumed G u := by
  have z:=before_unread c guard D id t ss G s.2 valid.1 s.1 valid.2 u hu
  exact ⟨z.1.trans valid.1,z.2⟩

theorem requests_append (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (a v : List (Window k×Request)) (s : Position n k cap b) :
    physicalRequests c guard D id t (a++v) s=(physicalRequests c guard D id t a s).bind
      (physicalRequests c guard D id t v) := by
  obtain ⟨f,U⟩:=s
  induction a generalizing f U with
  | nil=>simp [physicalRequests,stateBefore,PMF.pure_bind]
  | cons u a ih=>obtain ⟨j,q⟩:=u
                 simp only [physicalRequests,List.cons_append,stateBefore,PMF.bind_bind]
                 congr 1;funext z;congr 1;funext xs;congr 1;funext y
                 exact ih y _

def stageOld (c : CopyCode n k cap b) (g : Fin k) (f : FullHistory n k cap b) : List (Record n) :=
  match f.current with
  | none=>[]
  | some s=>(visible c s g).filter (surviving s.censors[g.val])

def startRef (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (g : Fin k) (i : ℕ)
    (f : FullHistory n k cap b) (rows : List (Record n)) : FullHistory n k cap b :=
  match f.current with
  | none=>recordEvent f (.boundary (.reference g i)) [] none none
  | some s=>boundaryFrame c guard f (.reference g i) rows (fromReference c s g rows)

def givenDigits (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k) (i t : ℕ)
    (s : Position n k cap b) (pair degree : Fin m→Fin t) : PMF (Position n k cap b) :=
  datedContinuation c guard D id tab g i (startRef c guard g i s.1) (fun u V=>PMF.pure (u,V))
    (stageDates (fun (x : Record n)=>id x.edge) (stageOld c g s.1) s.2
      (fun e=>pairMark (pair e)) (fun e=>degreeMark (degree e)))

private theorem outcome_eq {T : Type} (p q : PMF T) (h : ∀E : Set T,(p.toOuterMeasure E).toReal=(q.toOuterMeasure E).toReal) :
    p=q := by
  apply PMF.ext;intro s
  apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top s) (q.apply_ne_top s)).mp
  simpa [PMF.toOuterMeasure_apply_singleton] using h {s}

theorem physical_pair_law (X : TrainingTest n m) (positive : ∀i,0<X.digits i) (G : GraphInput n)
    (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (tab : Fin m→EdgeTicket k D) (g : Fin k) (i : ℕ) (large : 2≤X.digits i)
    (s : Position n k cap b) (valid : consumed G s) (rate : c.referenceRate g i=1/(X.digits i:ℚ)) :
    physicalRequests c guard D id tab (stageRequests g i (X.digits i)) s=
      (trainingTapeLaw X positive 1 i).bind (fun d=>givenDigits c guard D id tab g i (X.digits i) s d.1 d.2.1) := by
  let old:=stageOld c g s.1
  let build:=startRef c guard g i s.1
  have rewind : tracedOp c guard (.boundary (.reference g i)) s.1=
      (replayCoins ((1:ℚ)/(X.digits i)) old).map build:=by
    cases eq : s.1.current with
    | none=>simp [tracedOp,eq,old,stageOld,replayCoins,PMF.pure_map,build,startRef]
    | some f=>
      rw [reference_action c guard g i s.1 f eq,rate]
      have b : build=fun rows=>boundaryFrame c guard s.1 (.reference g i) rows (fromReference c f g rows):=by
        funext rows;simp [build,startRef,eq]
      simp [b,old,stageOld,eq]
  have safe : (old.map Record.edge).Nodup ∧ ∀x∈old,∀y∈s.2,x.edge≠y.edge:=by
    cases eq : s.1.current with
    | none=>simp [old,stageOld,eq]
    | some f=>simpa only [old,stageOld,eq] using
        actual_replay_sources c f g G s.2 valid.1 (valid.2 f eq) (surviving f.censors[g.val])
  apply outcome_eq;intro E
  rw [trainingTape_event]
  have proj:=three_digits_for_entry c guard D id tab g i (X.digits i) large s.1 build old s.2 rewind
        safe.1 safe.2 (fun f V=>PMF.pure (f,V)) E
  have pp (q : PMF (Position n k cap b)) :
      q.bind (fun out=>PMF.pure (out.1,out.2))=q := PMF.bind_pure q
  simpa only [pp,physicalRequests,TrainingTest.tapeMean,givenDigits,build,old] using proj

end MatchingPTAS.CausalCall
