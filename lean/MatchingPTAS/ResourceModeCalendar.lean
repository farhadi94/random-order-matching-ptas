import MatchingPTAS.ResourceFrameShape
import MatchingPTAS.CausalCommandPlan

/-! # The physical mark-only / full group calendar always uses legal modes -/
namespace MatchingPTAS.Resources
variable {k : ℕ}

inductive ModeRun : (Fin k→PhaseMode) → List (Window k) → (Fin k→PhaseMode) → Prop
  | nil (phase) : ModeRun phase [] phase
  | cons {phase final} {w : Window k} {ws : List (Window k)} :
    beforeMode phase w → ModeRun (afterMode phase w) ws final → ModeRun phase (w::ws) final

theorem ModeRun.append {p q r : Fin k→PhaseMode} {xs ys : List (Window k)}
    (a : ModeRun p xs q) (b : ModeRun q ys r) : ModeRun p (xs++ys) r := by
  induction a with
  | nil=>exact b
  | cons pre _ ih=>exact .cons pre (ih b)

def readyModes (k : ℕ) : Fin k→PhaseMode := fun _=>.ready
def busyMode (j : Fin k) (m : PhaseMode) : Fin k→PhaseMode := fun i=>if i=j then m else .ready

private theorem active_after (j : Fin k) (m : PhaseMode) (w : Window k) {v : PhaseMode}
    (gr : modeGroup w=j) (next : destMode w=some v) :
    afterMode (busyMode j m) w=busyMode j v := by
  funext i;by_cases h : i=j <;> simp [afterMode,gr,next,busyMode,h]

private theorem ready_busy (j : Fin k) : busyMode j .ready=readyModes k := by
  funext i;simp [busyMode,readyModes]
private theorem active_before (j : Fin k) (m : PhaseMode) (w : Window k)
    (gr : modeGroup w=j) (need : sourceMode w=some m) : beforeMode (busyMode j m) w := by
  intro a q;rw [need] at q;cases q;simp [gr,busyMode]

theorem four_modes (j : Fin k) (i : ℕ) :
    ModeRun (readyModes k) [.reference j i,.candidates j i,.degrees j i,.close j i] (readyModes k) := by
  rw [←ready_busy j]
  apply ModeRun.cons (active_before j .ready _ rfl rfl)
  rw [active_after j _ _ rfl (show destMode (.reference j i)=_ from rfl)]
  apply ModeRun.cons (active_before j .reference _ rfl rfl)
  rw [active_after j _ _ rfl (show destMode (.candidates j i)=_ from rfl)]
  apply ModeRun.cons (active_before j .candidate _ rfl rfl)
  rw [active_after j _ _ rfl (show destMode (.degrees j i)=_ from rfl)]
  apply ModeRun.cons (active_before j .degree _ rfl rfl)
  rw [active_after j _ _ rfl (show destMode (.close j i)=_ from rfl)]
  exact .nil _

private theorem mark_modes (j : Fin k) : ModeRun (readyModes k) [.mark j] (readyModes k) := by
  apply ModeRun.cons (by intro a h;cases h)
  have e : afterMode (readyModes k) (.mark j)=readyModes k := by funext i;simp [afterMode,destMode]
  rw [e];exact .nil _

private theorem freeze_modes (j : Fin k) (N : ℕ) : ModeRun (readyModes k) [.freeze j N] (readyModes k) := by
  rw [←ready_busy j]
  apply ModeRun.cons (active_before j .ready _ rfl rfl)
  rw [active_after j _ _ rfl (show destMode (.freeze j N)=_ from rfl)]
  exact .nil _

theorem mode_calendar (I D : ℕ) (N : Fin k→ℕ) (p : Fin k→ℚ) (t : Fin k→ℕ→ℕ) :
    ModeRun (readyModes k) ((CausalCommandPlan.program I D N p t).map Prod.fst) (readyModes k) := by
  rw [CausalCommandPlan.program_projection]
  have block (j : Fin k) : ModeRun (readyModes k) (CausalCall.groupWindows I D N j) (readyModes k) := by
    unfold CausalCall.groupWindows;split
    · exact .nil _
    · split
      · exact mark_modes _
      · apply ModeRun.append _ (freeze_modes j _)
        apply (mark_modes j).append
        unfold CausalCall.trainingWindows
        induction (List.range (N j)) with
        | nil=>exact .nil _
        | cons i is ih=>exact (four_modes j i).append ih
  unfold CausalCall.windows
  induction (List.finRange k) with
  | nil=>exact .nil _
  | cons j js ih=>exact (block j).append ih

end MatchingPTAS.Resources
