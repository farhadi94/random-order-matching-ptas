import MatchingPTAS.ResourceClockTrace
import MatchingPTAS.CausalCallAcquisition
import MatchingPTAS.ResourceKnownController

/-! An auxiliary record of the controller's actual same-edge votes. Forgetting
it recovers the ordinary window program. No log is stored by that program. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength Sampling Acquisition
open scoped Classical
variable {n k cap b : ℕ}

abbrev VoteRecord (n k : ℕ) := Vector Bool k × Record n
abbrev Journal (n k cap b : ℕ) := Option (Frame n k cap b) × List (VoteRecord n k)

def opStep (p : QuotaProgram n (Window k) (Option (Frame n k cap b))) :
    Op (Window k) (Record n) → Option (Frame n k cap b) → PMF (Option (Frame n k cap b))
  | .boundary w=>p.enter w
  | .arrival w x=>fun s=>p.offer w s x

def journalStep (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (op : Op (Window k) (Record n))
    (old : Journal n k cap b) : PMF (Journal n k cap b) :=
  match op with
  | .boundary w=>((copyProgram c colors guard).enter w old.1).map (fun f=>(f,old.2))
  | .arrival w x=> match old.1 with
    | none=>PMF.pure old
    | some f=>(voteSet (c.candidate f.colors) c.prefixRates f.policies x).map (fun votes=>
      let next:=applyPhysical c w f votes x
      (if guard next then some next else none,(votes,x)::old.2))

theorem journal_one (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (op : Op (Window k) (Record n)) (old : Journal n k cap b) :
    (journalStep c colors guard op old).map Prod.fst=opStep (copyProgram c colors guard) op old.1 := by
  rcases old with ⟨_|s,hist⟩ <;> cases op with
  | boundary w=>simp [journalStep,opStep,PMF.map_comp,Function.comp_def];exact PMF.map_id _
  | arrival w x=>
    first | rfl | simp [journalStep,opStep,copyProgram,offerWindow,PMF.map_comp,Function.comp_def,PMF.pure_map]

def journalOps (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (p : PMF (Journal n k cap b)) :
    List (Op (Window k) (Record n)) → PMF (Journal n k cap b)
  | []=>p
  | op::ops=>journalOps c colors guard (p.bind (journalStep c colors guard op)) ops

theorem forget_journal (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (p : PMF (Journal n k cap b)) (ops : List (Op (Window k) (Record n))) :
    (journalOps c colors guard p ops).map Prod.fst=evalOps (copyProgram c colors guard) (p.map Prod.fst) ops := by
  induction ops generalizing p with
  | nil=>rfl
  | cons op ops ih=>
    rw [journalOps,ih,PMF.map_bind]
    simp_rw [journal_one]
    cases op <;> simp [evalOps,PMF.bind_map,Function.comp_def,opStep]

def yesRows (j : Fin k) (log : List (VoteRecord n k)) : List (Record n) :=
  (log.reverse.filter (fun row=>row.1[j.val])).map Prod.snd

private theorem boundary_boxes (c : CopyCode n k cap b) (w : Window k) (s t : Frame n k cap b)
    (possible : t∈(enterWindow c w s).support) : t.boxes=s.boxes := by
  cases w with
  | mark g | reference g _=>
    obtain ⟨_,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp possible
    rfl
  | candidates g i | degrees g i | close g i | freeze g i=>
    simp only [enterWindow,PMF.mem_support_pure_iff] at possible
    subst t
    rfl

def BoxesCorrect (s : Journal n k cap b) : Prop := ∀ f,s.1=some f → ∀j : Fin k,
    f.boxes[j.val]=(yesRows j s.2).foldl Box.offer (.live [] (by simp))

theorem journal_preserves_boxes (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (op : Op (Window k) (Record n)) (old next : Journal n k cap b)
    (prior : BoxesCorrect old) (possible : next∈(journalStep c colors guard op old).support) : BoxesCorrect next := by
  rcases old with ⟨os,log⟩
  cases op with
  | boundary w=>
    obtain ⟨t,ht,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp possible
    intro f eq j
    change t=some f at eq;subst t
    cases os with
    | none=>simp [copyProgram] at ht
    | some old=>
      obtain ⟨s,run,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp ht
      by_cases pass : guard s <;> simp [pass] at eq
      subst s
      change f.boxes[j.val]=_
      rw [boundary_boxes c w old f run]
      exact prior old rfl j
  | arrival w x=>
    cases os with
    | none=>
      simp [journalStep] at possible
      subst next
      exact prior
    | some old=>
      obtain ⟨bits,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp possible
      intro f eq j
      let fresh:=applyPhysical c w old bits x
      change (if guard fresh then some fresh else none)=some f at eq
      by_cases pass : guard fresh <;> simp [pass] at eq
      subst f
      change fresh.boxes[j.val]=(yesRows j ((bits,x)::log)).foldl Box.offer _
      have oldBox:=prior old rfl j
      change old.boxes[j.val]=(yesRows j log).foldl Box.offer _ at oldBox
      unfold fresh
      rw [physical_boxes]
      by_cases yes : bits[j.val] <;> simp [saveVotes,yesRows,yes,oldBox]

theorem journal_boxes (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (ops : List (Op (Window k) (Record n))) (p : PMF (Journal n k cap b))
    (initial : ∀s∈p.support,BoxesCorrect s) : ∀t∈(journalOps c colors guard p ops).support,BoxesCorrect t := by
  induction ops generalizing p with
  | nil=>exact initial
  | cons op ops ih=>
    apply ih
    intro next hp
    obtain ⟨old,hr,hh⟩:=(PMF.mem_support_bind_iff _ _ _).mp hp
    exact journal_preserves_boxes c colors guard op old next (initial old hr) hh

def journalStart (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) : PMF (Journal n k cap b) :=
  (copyProgram c colors guard).start.map (fun s=>(s,[]))

/-- Includes the actual guarded color initialization. Every projected
physical execution has a genuine vote log and exact per-slot contents. -/
theorem actual_journal (c : CopyCode n k cap b) (colors : PMF (Vector (Finset (Fin n)) b))
    (guard : Frame n k cap b → Bool) (ops : List (Op (Window k) (Record n))) :
    let q:=journalOps c colors guard (journalStart c colors guard) ops
    q.map Prod.fst=evalOps (copyProgram c colors guard) (copyProgram c colors guard).start ops ∧
    ∀t∈q.support,BoxesCorrect t := by
  dsimp only
  refine ⟨?_,journal_boxes c colors guard ops _ ?_⟩
  · rw [forget_journal,journalStart,PMF.map_comp]
    have proj : (Prod.fst ∘ (fun z : Option (Frame n k cap b)=>(z,([] : List (VoteRecord n k)))))=id := rfl
    rw [proj,PMF.map_id]
  · intro t ht
    obtain ⟨s,hs,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp ht
    obtain ⟨χ,_,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp hs
    intro f ef j
    change s=some f at ef
    have bindEq:=eq.trans ef
    by_cases pass : guard (emptyFrame (k:=k) (cap:=cap) χ) <;> simp [pass] at bindEq
    subst f
    simp [emptyFrame,yesRows]

/-- Under the observed routing of the late same-edge votes, the EOF box
contains exactly the graph returned by the physical hash, including the
case where the hard cap discards every stored label. -/
theorem journal_slot_return (s : Journal n k cap b) (correct : BoxesCorrect s) (f : Frame n k cap b)
    (live : s.1=some f) (j : Fin k) (xs : List (Record n)) (keep : Edge n → Bool)
    (uniq : (xs.map Record.edge).Nodup) (late : yesRows j s.2=xs.filter (fun x=>keep x.edge)) :
    edgeSet f.boxes[j.val].rows.toFinset=archiveFromStream (cap+1) keep (xs.map Record.edge) := by
  rw [correct f live j,late]
  exact physical_slot_return xs keep uniq

end MatchingPTAS.CausalCall
