import MatchingPTAS.SamplingStageFrames

/-! Exact prefix induction for the executable training windows and the final
departure policy. Prior arrays, including departure counters, are preserved
between successive close and reference boundaries. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources SamplingDriver
open scoped Classical
variable {n k cap b : ℕ}

def trainingFrames (c : CopyCode n k cap b) (j : Fin k) (vote : Record n→Vector Bool k)
    (samples : ℕ→StageRecords n) (start : Frame n k cap b) : ℕ→Frame n k cap b
  | 0=>start
  | i+1=>(samples i).read c j i (trainingFrames c j vote samples start i) vote

theorem frame_progress (s : StageRecords n) (c : CopyCode n k cap b) (j : Fin k) (i : ℕ)
    (f : Frame n k cap b) (v : Record n→Vector Bool k) :
    let done:=s.read c j i f v
    done.colors=f.colors ∧ done.policies=f.policies ∧ done.censors=f.censors := by
  let g:=c.group j
  let ref:=chosenBoundary c f s.replay (.reference g i)
  let h:=frameRows c (.reference g i) v s.first ref
  let cand:=chosenBoundary c h [] (.candidates g i)
  let q:=frameRows c (.candidates g i) v s.second cand
  let deg:=chosenBoundary c q [] (.degrees g i)
  have H:=read_arrays .reference c j i v s.first ref
  have Q:=read_arrays .candidates c j i v s.second cand
  have Z:=read_arrays .degrees c j i v s.third deg
  exact ⟨Z.1.trans (Q.1.trans H.1),Z.2.1.trans (Q.2.1.trans H.2.1),Z.2.2.1.trans (Q.2.2.1.trans H.2.2.1)⟩

theorem frozen_departure (c : CopyCode n k cap b) (cfg : Config n) (j : Fin k) (N : ℕ)
    (vote : Record n→Vector Bool k) (samples : ℕ→StageRecords n) (start : Frame n k cap b)
    (init : start.scratch[j.val]=.frozen (initial n)) :
    let frames:=trainingFrames c j vote samples start
    let batch:=fun i=>(samples i).batch c j (frames i) vote
    (∀i<N,((samples i).observed c j (frames i) vote).length≤cap) →
    (∀i<N,c.degreeLimit j i=cfg.degreeLimit i) →
    (∀i<N,∀v,c.score (frames i).colors (frames i).censors (advance (frames i).boxes vote (samples i).first)
      j i ((samples i).observed c j (frames i) vote) v=cfg.size i*refEstimate cfg i (batch i).reference v) →
    (chosenBoundary c (frames N) [] (.freeze (c.group j) N)).policies[j.val]=
      some ⟨N,(run cfg batch N).stamp⟩ := by
  intro frames batch room limits score
  have progress (i : ℕ) (upto : i≤N) : (frames i).scratch[j.val]=.frozen (run cfg batch i) := by
    induction i with
    | zero=>exact init
    | succ i ih=>
      exact stage_arrays c cfg j i (frames i) (samples i) vote (run cfg batch i) (ih (by omega))
        (room _ (by omega)) (limits _ (by omega)) (score _ (by omega))
  simp [chosenBoundary,progress N le_rfl,frozenStatus]

end MatchingPTAS.CausalCall
