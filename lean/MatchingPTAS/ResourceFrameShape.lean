import MatchingPTAS.ResourcePhaseShape

/-! # Shape of every actual frame immediately before its guard test -/
namespace MatchingPTAS.Resources
variable {n k cap b : ℕ}

def beforeMode (phase : Fin k→PhaseMode) (w : Window k) := ∀m,sourceMode w=some m → phase (modeGroup w)=m
def afterMode (phase : Fin k→PhaseMode) (w : Window k) (j : Fin k) :=
  if j=modeGroup w then (destMode w).getD (phase j) else phase j

private theorem busy_after (p : Fin k→PhaseMode) (w : Window k) (j : Fin k) (m : PhaseMode)
    (eq : j=modeGroup w) (out : destMode w=some m) : afterMode p w j=m := by
  simp [afterMode,eq,out]
private theorem idle_after (p : Fin k→PhaseMode) (w : Window k) (j : Fin k)
    (ne : j≠modeGroup w) : afterMode p w j=p j := by simp [afterMode,ne]

/-- Count the records in the realized replay sample. -/
def replayRoom (code : CopyCode n k cap b) (s : Frame n k cap b) : Window k→Frame n k cap b→Prop
  | .reference g _,f=>∃hits : List (Record n),hits.length≤cap ∧
    f={s with scratch:=groupMap code g s.scratch (fun _ prior=>replaySlot prior hits)}
  | _,_=>True

theorem live_entry (code : CopyCode n k cap b) (w : Window k) (s f : Frame n k cap b)
    (old : Fin k→PhaseMode) (valid : ValidModes code s old) (pre : beforeMode old w)
    (actual : f∈(enterWindow code w s).support) (room : replayRoom code s w f) :
    ValidModes code f (afterMode old w) := by
  cases w with
  | mark g=>
    obtain ⟨_,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp actual
    intro j
    have same : afterMode old (.mark g) (code.group j)=old (code.group j) := by simp [afterMode,destMode]
    rw [same];exact valid j
  | reference g i=>
    obtain ⟨hits,fit,rfl⟩:=room
    intro j;refine ⟨?_,(valid j).2⟩
    simp only [groupMap_at]
    by_cases on : code.group j=g
    · rw [if_pos on,busy_after old (.reference g i) _ .reference on rfl];apply mode_replay _ hits _ fit
      have hpre : old g=.ready := pre .ready rfl
      simpa [on,hpre] using (valid j).1
    · rw [if_neg on,idle_after old (.reference g i) _ on];exact (valid j).1
  | candidates g i=>
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp actual
    intro j;refine ⟨?_,(valid j).2⟩;simp only [groupMap_at]
    by_cases on : code.group j=g
    · rw [if_pos on,busy_after old (.candidates g i) _ .candidate on rfl];apply mode_candidate
      have hpre : old g=.reference := pre .reference rfl
      simpa [on,hpre] using (valid j).1
    · rw [if_neg on,idle_after old (.candidates g i) _ on];exact (valid j).1
  | degrees g i=>
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp actual
    intro j;refine ⟨?_,(valid j).2⟩;simp only [groupMap_at]
    by_cases on : code.group j=g
    · rw [if_pos on,busy_after old (.degrees g i) _ .degree on rfl];apply mode_degrees
      have hpre : old g=.candidate := pre .candidate rfl
      simpa [on,hpre] using (valid j).1
    · rw [if_neg on,idle_after old (.degrees g i) _ on];exact (valid j).1
  | close g i=>
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp actual
    intro j;refine ⟨?_,(valid j).2⟩;simp only [groupMap_at]
    by_cases on : code.group j=g
    · rw [if_pos on,busy_after old (.close g i) _ .ready on rfl];apply mode_close
      have hpre : old g=.degree := pre .degree rfl
      simpa [on,hpre] using (valid j).1
    · rw [if_neg on,idle_after old (.close g i) _ on];exact (valid j).1
  | freeze g i=>
    obtain rfl:=(PMF.mem_support_pure_iff _ _).mp actual
    intro j;refine ⟨?_,(valid j).2⟩;simp only [groupMap_at]
    by_cases on : code.group j=g
    · rw [if_pos on,busy_after old (.freeze g i) _ .ready on rfl];rfl
    · rw [if_neg on,idle_after old (.freeze g i) _ on];exact (valid j).1

/-- The only scratch-array room needed on a physical arrival is at
the reference slots which will actually store this record. -/
def referenceRoom (code : CopyCode n k cap b) (s : Frame n k cap b) (w : Option (Window k))
    (vote : Vector Bool k) (r : Record n) : Prop :=
  let test := fun j : Fin k=>match w with
    | some (.reference g _)=>decide (code.group j=g) && code.ref g vote r && surviving s.censors[g.val] r
    | some (.candidates g _) | some (.degrees g _)=>decide (code.group j=g) && code.candidate s.colors j vote r
    | _=>false
  ∀ j p buf,s.scratch[j.val]=.reference p buf → test j=true → buf.rows.length<cap

theorem live_physical (code : CopyCode n k cap b) (s : Frame n k cap b) (w : Option (Window k))
    (vote : Vector Bool k) (r : Record n) (phase : Fin k→PhaseMode) (valid : ValidModes code s phase)
    (persistent : ∀j : Fin k,vote[j.val]=true → s.boxes[j.val].rows.length<cap)
    (temporary : referenceRoom code s w vote r) :
    ValidModes code (applyPhysical code w s vote r) phase := by
  intro j
  refine ⟨?_,?_⟩
  · cases w with
    | none=>exact (valid j).1
    | some w=>cases w with
      | mark g=>dsimp only [applyPhysical];split <;> exact (valid j).1
      | close _ _|freeze _ _=>exact (valid j).1
      | reference g i|candidates g i|degrees g i=>
        dsimp only [applyPhysical];rw [groupMap_at];split
        · rename_i grp
          apply mode_offer _ (valid j).1 _ r
          intro p buf eq hit
          apply temporary j p buf eq
          simpa [referenceRoom,grp] using hit
        · exact (valid j).1
  · rw [physical_boxes];exact protect_fits s vote r (fun j=>(valid j).2) persistent j

end MatchingPTAS.Resources
