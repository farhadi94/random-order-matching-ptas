import MatchingPTAS.SamplingTrainingBlocks

/-! The final departure of a numbered slot on the supported, guarded
original-record execution. The comparison uses the very same replay,
recorded at each reference boundary of the terminal history. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver
open scoped Classical
variable {n k cap b m : ℕ}

def trainingOps (g : Fin k) (s : ℕ→StageWindows n) : ℕ→List (Op (Window k) (Record n))
  | 0=>[]
  | i+1=>trainingOps g s i++(s i).ops g i

def sampleSequence (s : ℕ→StageWindows n) (r : ℕ→List (Record n)) (i : ℕ) := (s i).fill (r i)

theorem training_same_before (c : CopyCode n k cap b) (j : Fin k) (vote : Record n→Vector Bool k)
    (a z : ℕ→StageRecords n) (f : Frame n k cap b) (i : ℕ) (agree : ∀v < i,a v=z v) :
    trainingFrames c j vote a f i=trainingFrames c j vote z f i := by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [trainingFrames,trainingFrames,agree i (by omega),ih (fun v h=>agree v (by omega))]

theorem training_constant_votes (c : CopyCode n k cap b) (j : Fin k) (D : ℕ) (id : Edge n↪Fin m)
    (t : Fin m→EdgeTicket k D) (v : Record n→Vector Bool k) (s : ℕ→StageRecords n) (f : Frame n k cap b) (i : ℕ) :
    promisedVotes c (trainingFrames c j v s f i) D id t=promisedVotes c f D id t := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    have eq:=frame_progress (s i) c j i (trainingFrames c j v s f i) v
    unfold trainingFrames
    apply Eq.trans _ ih
    unfold promisedVotes;rw [eq.1,eq.2.1]

def recorded (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ) (id : Edge n ↪ Fin m)
    (t : Fin m→EdgeTicket k D) (s : ℕ→StageWindows n) (j : Fin k) (h out : FullHistory n k cap b)
    (f : Frame n k cap b) (r : ℕ→List (Record n)) (i : ℕ) : Prop :=
  let fr:=trainingFrames c j (promisedVotes c f D id t) (sampleSequence s r) f i
  let w:=Window.reference (c.group j) i
  replaySeen w (r i) out ∧
    (r i,chosenBoundary c fr (r i) w)∈(tracedEntry c w fr).support ∧
    guard (frameRows c w (promisedVotes c fr D id t) (s i).first (chosenBoundary c fr (r i) w))=true ∧
    ∃prior∈(ticketOps c guard D id t (trainingOps (c.group j) s i) h).support,prior.current=some fr

theorem realized_training (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (s : ℕ→StageWindows n) (j : Fin k) (N : ℕ)
    (f : Frame n k cap b) (h out : FullHistory n k cap b) (on : h.current=some f)
    (can : out∈(ticketOps c guard D id t (trainingOps (c.group j) s N) h).support) (alive : out.current≠none) :
    ∃r : ℕ→List (Record n), (∀i<N,recorded c guard D id t s j h out f r i) ∧
      out.current=some (trainingFrames c j (promisedVotes c f D id t) (sampleSequence s r) f N) := by
  let v:=promisedVotes c f D id t
  induction N generalizing out with
  | zero=>
    have eq : out=h:=by simpa only [trainingOps,ticketOps,List.map_nil,fixedOps,PMF.mem_support_pure_iff] using can
    subst out;exact ⟨fun _=>[],by omega,on⟩
  | succ i ih=>
    rw [trainingOps,ops_append] at can
    obtain ⟨mid,beg,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
    have midOn : mid.current≠none:=fun no=>alive (stopped_persists c guard D id t _ mid out no tail)
    obtain ⟨r,old,frame⟩:=ih mid beg midOn
    let fr:=trainingFrames c j v (sampleSequence s r) f i
    obtain ⟨xs,seen,allowed,pass,done⟩:=stage_from_ops_checked c guard D id t (s i) j i fr mid out frame tail alive
    let r' : ℕ→List (Record n):=Function.update r i xs
    have now : r' i=xs:=Function.update_self ..
    have earlier (a : ℕ) (ha : a < i) : r' a=r a:=Function.update_of_ne (by omega) ..
    have same (a : ℕ) (ha : a ≤ i) : trainingFrames c j v (sampleSequence s r') f a=
        trainingFrames c j v (sampleSequence s r) f a :=
      training_same_before c j v _ _ f a (fun z h=>congrArg ((s z).fill) (earlier _ (by omega)))
    refine ⟨r',?_,?_⟩
    · intro a ha
      by_cases last : a=i
      · subst a
        unfold recorded
        change replaySeen _ _ _ ∧ _ ∧ _
        rw [show trainingFrames c j (promisedVotes c f D id t) (sampleSequence s r') f i=fr from same i le_rfl,now]
        exact ⟨seen,allowed,pass,mid,beg,frame⟩
      · have before : a < i:=by omega
        obtain ⟨⟨ev,mem,step,replay⟩,support,guarded,prior⟩:=old a before
        unfold recorded
        rw [show trainingFrames c j (promisedVotes c f D id t) (sampleSequence s r') f a=_ from same a (by omega),earlier a before]
        exact ⟨⟨ev,trace_grows c guard D id t _ mid out tail ev mem,step,replay⟩,support,guarded,prior⟩
    · change out.current=some (((s i).fill (r' i)).read c j i (trainingFrames c j v (sampleSequence s r') f i) v)
      rw [now,same i le_rfl]
      have stable : promisedVotes c fr D id t=v:=training_constant_votes ..
      rw [stable] at done;exact done

theorem executed_group_departure (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (s : ℕ→StageWindows n) (j : Fin k) (N : ℕ)
    (f term : Frame n k cap b) (h out : FullHistory n k cap b) (on : h.current=some f)
    (can : out∈(ticketOps c guard D id t (trainingOps (c.group j) s N++cellOps (.freeze (c.group j) N) []) h).support)
    (alive : out.current=some term) (cfg : Config n) (start : f.scratch[j.val]=.frozen (initial n)) :
    let vote:=promisedVotes c f D id t
    ∃r : ℕ→List (Record n), (∀i<N,recorded c guard D id t s j h out f r i) ∧
      let samples:=sampleSequence s r
      let frames:=trainingFrames c j vote samples f
      let batch:=fun i=>(samples i).batch c j (frames i) vote
      (∀i<N,((samples i).observed c j (frames i) vote).length≤cap) →
      (∀i<N,c.degreeLimit j i=cfg.degreeLimit i) →
      (∀i<N,∀v,c.score (frames i).colors (frames i).censors (advance (frames i).boxes vote (samples i).first)
        j i ((samples i).observed c j (frames i) vote) v=cfg.size i*refEstimate cfg i (batch i).reference v) →
      term.policies[j.val]=some ⟨N,(run cfg batch N).stamp⟩ := by
  intro vote
  rw [ops_append] at can
  obtain ⟨mid,beg,finish⟩:=(PMF.mem_support_bind_iff _ _ _).mp can
  have live : out.current≠none:=by rw [alive];simp
  have midOn : mid.current≠none:=fun no=>live (stopped_persists c guard D id t _ mid out no finish)
  obtain ⟨r,observed,state⟩:=realized_training c guard D id t s j N f h mid on beg midOn
  refine ⟨r,?_,?_⟩
  · intro i hi
    obtain ⟨⟨ev,mem,step,replayed⟩,allowed,guarded,prior⟩:=observed i hi
    exact ⟨⟨ev,trace_grows c guard D id t _ mid out finish ev mem,step,replayed⟩,allowed,guarded,prior⟩
  · intro samples frames batch room limit score
    obtain ⟨xs,_,eq⟩:=live_cell c guard D id t (.freeze (c.group j) N) [] (frames N) mid out state finish live
    rw [eq] at alive
    have done : chosenBoundary c (frames N) [] (.freeze (c.group j) N)=term:=Option.some.inj alive
    rw [←done]
    exact frozen_departure c cfg j N vote samples f start room limit score

theorem recorded_shape_space (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (shape : ∀f,guard f=true→shapeGuard f=true) (D : ℕ) (id : Edge n↪Fin m)
    (t : Fin m→EdgeTicket k D) (s : ℕ→StageWindows n) (j : Fin k) (h out : FullHistory n k cap b)
    (f : Frame n k cap b) (r : ℕ→List (Record n)) (i : ℕ)
    (realized : recorded c guard D id t s j h out f r i) :
    let vote:=promisedVotes c f D id t
    let fr:=trainingFrames c j vote (sampleSequence s r) f i
    (((sampleSequence s r i).observed c j fr vote).length≤cap) ∧
      fits (votesOf vote) (bankOf fr.boxes) (s i).first := by
  intro vote fr
  have guarded:=realized.2.2.1
  have stable : promisedVotes c fr D id t=vote:=training_constant_votes c j D id t vote (sampleSequence s r) f i
  change guard (frameRows c (.reference (c.group j) i) (promisedVotes c fr D id t)
    (s i).first (chosenBoundary c fr (r i) (.reference (c.group j) i)))=true at guarded
  rw [stable] at guarded
  obtain ⟨room,old⟩:=shape_reference_space c j i fr (r i) (s i).first vote (shape _ guarded)
  exact ⟨by simpa [sampleSequence,StageWindows.fill,StageRecords.observed] using room,old⟩

theorem executed_policy (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (shape : ∀f,guard f=true→shapeGuard f=true) (D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (s : ℕ→StageWindows n) (j : Fin k) (N : ℕ)
    (f term : Frame n k cap b) (h out : FullHistory n k cap b) (on : h.current=some f)
    (can : out∈(ticketOps c guard D id t (trainingOps (c.group j) s N++cellOps (.freeze (c.group j) N) []) h).support)
    (alive : out.current=some term) (cfg : Config n) (start : f.scratch[j.val]=.frozen (initial n)) :
    let vote:=promisedVotes c f D id t
    ∃r : ℕ→List (Record n), (∀i<N,recorded c guard D id t s j h out f r i) ∧
      let samples:=sampleSequence s r
      let frames:=trainingFrames c j vote samples f
      let batch:=fun i=>(samples i).batch c j (frames i) vote
      (∀i<N,fits (votesOf vote) (bankOf (frames i).boxes) (samples i).first) ∧
      ((∀i<N,c.degreeLimit j i=cfg.degreeLimit i) →
      (∀i<N,∀v,c.score (frames i).colors (frames i).censors (advance (frames i).boxes vote (samples i).first)
        j i ((samples i).observed c j (frames i) vote) v=cfg.size i*refEstimate cfg i (batch i).reference v) →
      term.policies[j.val]=some ⟨N,(run cfg batch N).stamp⟩) := by
  intro vote
  obtain ⟨r,support,frozen⟩:=executed_group_departure c guard D id t s j N f term h out on can alive cfg start
  have room:=fun i hi=>recorded_shape_space c guard shape D id t s j h out f r i (support i hi)
  exact ⟨r,support,fun i hi=>(room i hi).2,frozen (fun i hi=>(room i hi).1)⟩

theorem recorded_space (c : CopyCode n k cap b) (width D : ℕ) (id : Edge n↪Fin m)
    (t : Fin m→EdgeTicket k D) (s : ℕ→StageWindows n) (j : Fin k) (h out : FullHistory n k cap b)
    (f : Frame n k cap b) (r : ℕ→List (Record n)) (i : ℕ)
    (realized : recorded c (frameGuard width) D id t s j h out f r i) :
    let vote:=promisedVotes c f D id t
    let fr:=trainingFrames c j vote (sampleSequence s r) f i
    (((sampleSequence s r i).observed c j fr vote).length≤cap) ∧
      fits (votesOf vote) (bankOf fr.boxes) (s i).first := by
  exact recorded_shape_space c (frameGuard width) (numeric_guard_shape width) D id t s j h out f r i realized

theorem executed_guarded_stamp (c : CopyCode n k cap b) (width D : ℕ)
    (id : Edge n ↪ Fin m) (t : Fin m→EdgeTicket k D) (s : ℕ→StageWindows n) (j : Fin k) (N : ℕ)
    (f term : Frame n k cap b) (h out : FullHistory n k cap b) (on : h.current=some f)
    (can : out∈(ticketOps c (frameGuard width) D id t (trainingOps (c.group j) s N++cellOps (.freeze (c.group j) N) []) h).support)
    (alive : out.current=some term) (cfg : Config n) (start : f.scratch[j.val]=.frozen (initial n)) :
    let vote:=promisedVotes c f D id t
    ∃r : ℕ→List (Record n), (∀i<N,recorded c (frameGuard width) D id t s j h out f r i) ∧
      let samples:=sampleSequence s r
      let frames:=trainingFrames c j vote samples f
      let batch:=fun i=>(samples i).batch c j (frames i) vote
      (∀i<N,fits (votesOf vote) (bankOf (frames i).boxes) (samples i).first) ∧
      ((∀i<N,c.degreeLimit j i=cfg.degreeLimit i) →
      (∀i<N,∀v,c.score (frames i).colors (frames i).censors (advance (frames i).boxes vote (samples i).first)
        j i ((samples i).observed c j (frames i) vote) v=cfg.size i*refEstimate cfg i (batch i).reference v) →
      term.policies[j.val]=some ⟨N,(run cfg batch N).stamp⟩) := by
  exact executed_policy c (frameGuard width) (numeric_guard_shape width) D id t s j N f term h out on can alive cfg start

end MatchingPTAS.CausalCall
