import MatchingPTAS.ResourceFrameGuard
import MatchingPTAS.ResourceQuotaInvariant

/-! # Provenance of permanent and temporary physical records -/
namespace MatchingPTAS.Resources
variable {n k cap b : ℕ} {P : Record n→Prop}

def AllRows (P : Record n→Prop) (f : Frame n k cap b) :=
  ∀j : Fin k, (∀r∈f.boxes[j.val].rows,P r) ∧ ∀r∈(fields f.scratch[j.val]).buf.rows,P r

private theorem replay_bound (p : ℚ) (xs : List (Record n)) (valid : ∀x∈xs,P x) :
    Supported (fun records=>∀x∈records,P x) (replayCoins p xs) := by
  let add := fun (prior : PMF (List (Record n))) (x : Record n)=>
    prior.bind (fun kept=>(coin p).map (fun yes=>if yes then x::kept else kept))
  have maintain (ys : List (Record n)) (prior : PMF (List (Record n)))
      (inputs : ∀x∈ys,P x) (old : Supported (fun s=>∀x∈s,P x) prior) :
      Supported (fun s=>∀x∈s,P x) (ys.foldl add prior) := by
    induction ys generalizing prior with
    | nil=>exact old
    | cons y ys ih=>
      apply ih _ (fun x hx=>inputs x (List.mem_cons_of_mem _ hx))
      intro out hout x hx
      obtain ⟨seen,hseen,now⟩ := (PMF.mem_support_bind_iff _ _ _).mp hout
      obtain ⟨yes,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp now
      cases yes with
      | false=>exact old _ hseen x hx
      | true=>
        obtain eq|h := List.mem_cons.mp hx
        · exact eq ▸ inputs y List.mem_cons_self
        · exact old _ hseen x h
  apply maintain xs _ valid
  intro s hs
  have eq : s=[] := by simpa using hs
  simp [eq]

private def safeWork (z : WorkSlot n cap) := ∀r∈(fields z).buf.rows,P r

private theorem offer_safe (s : WorkSlot n cap) (old : safeWork (P:=P) s) (yes : Bool) (x : Record n)
    (input : P x) : safeWork (P:=P) (onArrival s yes x) := by
  cases yes with
  | false=>exact old
  | true=>
    cases s with
    | reference s bx=>
      intro y hy
      obtain eq|h := Box.offer_source bx x y hy
      · exact eq ▸ input
      · exact old _ h
    | candidates|degrees|frozen|stopped=>simp [safeWork,onArrival,fields,Box.rows]

private theorem work_map (code : CopyCode n k cap b) (g : Fin k) (s : Frame n k cap b)
    (old : AllRows P s) (f : Fin k→WorkSlot n cap→WorkSlot n cap)
    (change : ∀j,safeWork (P:=P) (f j s.scratch[j.val])) (j : Fin k) :
    safeWork (P:=P) (groupMap code g s.scratch f)[j.val] := by
  rw [groupMap_at];split;exact change j;exact (old j).2

theorem arrival_rows (code : CopyCode n k cap b) (z : Option (Window k)) (s : Frame n k cap b)
    (old : AllRows P s) (votes : Vector Bool k) (r : Record n) (input : P r) :
    AllRows P (applyPhysical code z s votes r) := by
  intro j
  constructor
  · rw [physical_boxes]
    intro x hx;obtain eq|h := saveVotes_rows _ _ _ _ _ hx
    · exact eq ▸ input
    · exact (old j).1 _ h
  · change safeWork (P:=P) _
    cases z with
    | none=>exact (old j).2
    | some z=>
      cases z with
      | mark g=>simp only [applyPhysical];split <;> exact (old j).2
      | reference g i|candidates g i|degrees g i=>
        apply work_map code g s old _ _ j
        intro a;exact offer_safe _ (old a).2 _ r input
      | close|freeze=>exact (old j).2

private theorem visible_safe (code : CopyCode n k cap b) (s : Frame n k cap b) (g : Fin k)
    (h : AllRows P s) {x : Record n} (hx : x∈visible code s g) : P x := by
  obtain ⟨j,hj⟩ := (sourceRows_iff s.boxes x).mp (List.mem_filter.mp hx).1
  exact (h j).1 x hj

private theorem safeReplay (s : WorkSlot n cap) (rows : List (Record n)) (mem : ∀x∈rows,P x) :
    safeWork (P:=P) (replaySlot s rows) := by
  cases s with
  | frozen prior=>
    by_cases small : rows.length≤cap
    · simpa only [replaySlot,dif_pos small,safeWork,fields,Box.rows] using mem
    · simp [replaySlot,small,safeWork,fields,Box.rows]
  | reference|candidates|degrees|stopped=>simp [replaySlot,safeWork,fields,Box.rows]

theorem entry_rows (code : CopyCode n k cap b) (z : Window k) (s : Frame n k cap b)
    (old : AllRows P s) : Supported (AllRows P) (enterWindow code z s) := by
  intro out hout
  cases z with
  | mark g=>
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hout
    exact old
  | reference g i=>
    obtain ⟨hits,hh,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hout
    have ps := replay_bound (code.referenceRate g i) ((visible code s g).filter (surviving s.censors[g.val]))
      (fun _ hx=>visible_safe code s g old (List.mem_filter.mp hx).1) hits hh
    intro j
    refine ⟨(old j).1,work_map code g s old _ ?_ j⟩
    intro z
    exact safeReplay _ _ ps
  | candidates g i=>
    have eq := (PMF.mem_support_pure_iff _ _).mp hout
    subst out;intro j
    refine ⟨(old j).1,work_map code g s old _ ?_ j⟩
    intro z;cases state : s.scratch[z.val] with
    | reference prior bx=>cases bx <;> simp [openCandidates,safeWork,fields,Box.rows]
    | candidates|degrees|frozen|stopped=>simp [openCandidates,safeWork,fields,Box.rows]
  | degrees g i|close g i|freeze g i=>
    all_goals
      have eq := (PMF.mem_support_pure_iff _ _).mp hout
      subst out;intro j
      refine ⟨(old j).1,work_map code g s old _ ?_ j⟩
      intro t;cases s.scratch[t.val] <;> simp [openDegrees,completeStage,safeWork,fields,Box.rows]

def FrameInvariant (P : Record n→Prop) (guard : Frame n k cap b→Bool) (s : Option (Frame n k cap b)) : Prop :=
  match s with | none=>True | some f=>guard f=true ∧ AllRows P f

private theorem pass_guard {guard : Frame n k cap b→Bool} (f : Frame n k cap b) (h : AllRows P f) :
    FrameInvariant P guard (if guard f then some f else none) := by
  split
  · exact ⟨by assumption,h⟩
  · trivial

theorem reached_rows (guard : Frame n k cap b→Bool) (code : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (law : PMF (List (Window k×ℕ))) (xs : List (Record n)) (hp : ∀x∈xs,P x) :
    let M:=knownCopy code colors guard law
    ∀st∈(M.read M.start xs).support,
      (∀f,st.2=some f→ guard f=true ∧ AllRows P f) ∧ ∃plan∈law.support,st.1=clockAt plan xs.length := by
  let pr := copyProgram code colors guard
  have hstart : Supported (FrameInvariant P guard) pr.start := by
    intro st h;obtain ⟨c,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    apply pass_guard;intro j;simp [emptyFrame,fields,Box.rows]
  have en : ∀j s,FrameInvariant P guard s→Supported (FrameInvariant P guard) (pr.enter j s) := by
    intro j s h t ht;cases s with
    | none=>have := (PMF.mem_support_pure_iff _ _).mp ht;subst t;trivial
    | some s=>
      obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      exact pass_guard _ (entry_rows code j s h.2 u hu)
  have ofr : ∀j s e,FrameInvariant P guard s→ P e→Supported (FrameInvariant P guard) (pr.offer j s e) := by
    intro j s e h he t ht;cases s with
    | none=>have := (PMF.mem_support_pure_iff _ _).mp ht;subst t;trivial
    | some s=>
      obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      obtain ⟨votes,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
      exact pass_guard _ (arrival_rows code j s h.2 votes e he)
  intro M st hst
  obtain ⟨safe,route⟩ := quota_trajectory pr law _ _ hstart en ofr xs hp st hst

  refine ⟨?_,route⟩
  intro f eq;rw [eq] at safe;exact safe

/-- Every retained weighted record and every temporary marker came from
the physical sequence processed so far, with its original endpoints and weight. -/
theorem known_frame_provenance (guard : Frame n k cap b→Bool) (code : CopyCode n k cap b)
    (colors : PMF (Vector (Finset (Fin n)) b)) (law : PMF (List (Window k×ℕ))) (xs : List (Record n)) :
    let M:=knownCopy code colors guard law
    ∀st∈(M.read M.start xs).support, ∀f,st.2=some f→AllRows (fun x=>x∈xs) f := by
  intro M st hs f hf
  exact ((reached_rows guard code colors law xs (fun _ hx=>hx) st hs).1 f hf).2

end MatchingPTAS.Resources
