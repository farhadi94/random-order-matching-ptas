import MatchingPTAS.ResourceGuardLaw

/-! # Shape of a live sampling slot and the two possible physical cap failures -/
namespace MatchingPTAS.Resources
variable {n k cap b : ℕ}

inductive PhaseMode | ready | reference | candidate | degree deriving DecidableEq

def modeOf : WorkSlot n cap→Option PhaseMode
  | .frozen _=>some .ready
  | .reference _ (.live ..)=>some .reference
  | .candidates ..=>some .candidate
  | .degrees ..=>some .degree
  | _=>none

def sourceMode : Window k→Option PhaseMode
  | .mark _=>none
  | .reference .. | .freeze ..=>some .ready
  | .candidates ..=>some .reference
  | .degrees ..=>some .candidate
  | .close ..=>some .degree

def destMode : Window k→Option PhaseMode
  | .mark _=>none
  | .reference ..=>some .reference
  | .candidates ..=>some .candidate
  | .degrees ..=>some .degree
  | .close .. | .freeze ..=>some .ready

def modeGroup : Window k→Fin k
  | .mark j|.reference j _|.candidates j _|.degrees j _|.close j _|.freeze j _=>j

theorem mode_alive (s : WorkSlot n cap) {m : PhaseMode} (ok : modeOf s=some m) :
    scratchAlive s=true := by
  cases s with
  | reference p buf=>cases buf <;> simp_all [modeOf,scratchAlive,isStopped]
  | _=>simp_all [modeOf,scratchAlive]

theorem mode_offer (s : WorkSlot n cap) {m : PhaseMode} (valid : modeOf s=some m)
    (accept : Bool) (r : Record n) (room : ∀p buf,s=.reference p buf → accept=true → buf.rows.length<cap) :
    modeOf (onArrival s accept r)=some m := by
  cases accept with
  | false=>exact valid
  | true=>
    cases s with
    | reference p buf=>
      cases buf with
      | stopped=>simp [modeOf] at valid
      | live rows fit=>
        have size:=room p (.live rows fit) rfl rfl
        change rows.length<cap at size
        simpa only [onArrival,Bool.not_true,Bool.false_eq_true,if_false,Box.offer,dif_pos size,modeOf] using valid
    | _=>exact valid

theorem mode_replay (s : WorkSlot n cap) (hits : List (Record n)) (h : modeOf s=some .ready) (size : hits.length≤cap) :
    modeOf (replaySlot s hits)=some .reference := by
  cases s with
  | frozen=>simp [replaySlot,size,modeOf]
  | reference p buf=>cases buf <;> simp [modeOf] at h
  | _=>simp [modeOf] at h

theorem mode_candidate (s : WorkSlot n cap) (i : ℕ) (f : List (Record n)→Fin n→ℚ)
    (h : modeOf s=some .reference) : modeOf (openCandidates i f s)=some .candidate := by
  cases s with
  | reference p buf=>cases buf <;> simp_all [openCandidates,modeOf]
  | _=>simp [modeOf] at h
theorem mode_degrees (s : WorkSlot n cap) (h : modeOf s=some .candidate) : modeOf (openDegrees s)=some .degree := by
  cases s with
  | candidates=>rfl
  | reference p buf=>cases buf <;> simp [modeOf] at h
  | _=>simp [modeOf] at h
theorem mode_close (s : WorkSlot n cap) (i : ℕ) (p : ℚ) (h : modeOf s=some .degree) :
    modeOf (completeStage i p s)=some .ready := by
  cases s with
  | degrees=>rfl
  | reference prior buf=>cases buf <;> simp [modeOf] at h
  | _=>simp [modeOf] at h

def ValidModes (code : CopyCode n k cap b) (f : Frame n k cap b) (phase : Fin k→PhaseMode) :=
  ∀j : Fin k,modeOf f.scratch[j.val]=some (phase (code.group j)) ∧ isStopped f.boxes[j.val]=false

theorem modes_shape (code : CopyCode n k cap b) (f : Frame n k cap b) (phase : Fin k→PhaseMode)
    (ok : ValidModes code f phase) : Structural f := fun j=>⟨mode_alive _ (ok j).1,(ok j).2⟩

theorem protect_fits (f : Frame n k cap b) (vote : Vector Bool k) (r : Record n)
    (live : ∀j : Fin k,isStopped f.boxes[j.val]=false) (fit : ∀j : Fin k,vote[j.val]=true → f.boxes[j.val].rows.length<cap)
    (j : Fin k) : isStopped (saveVotes f.boxes vote r)[j.val]=false := by
  simp only [saveVotes,Vector.getElem_ofFn];split
  · have hj:=fit j ‹_›;have hj':=live j
    cases eq : f.boxes[j.val] with
    | stopped=>rw [eq] at hj';contradiction
    | live rows size=>rw [eq] at hj;change rows.length<cap at hj;simp [Box.offer,hj,isStopped]
  · exact live j

end MatchingPTAS.Resources
