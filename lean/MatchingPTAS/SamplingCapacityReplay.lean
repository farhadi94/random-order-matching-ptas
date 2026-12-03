import MatchingPTAS.SamplingCapacityState

noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver UnknownLength
open scoped Classical
variable {n k cap b : ℕ}

private theorem dedup_simple {A : Type} [BEq A] [LawfulBEq A] (xs : List A) : xs.eraseDups.Nodup := by
  cases xs with
  | nil=>simp
  | cons x ys=>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,dedup_simple _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem replay_simple (rate : ℚ) (xs ys : List (Record n)) (simple : xs.Nodup)
    (visit : ys∈(replayCoins rate xs).support) : ys.Nodup := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil=>simp [replayCoins] at visit;subst ys;simp
  | append_singleton xs x ih=>
    unfold replayCoins at visit;rw [List.foldl_append] at visit
    obtain ⟨prior,old,after⟩:=(PMF.mem_support_bind_iff _ _ _).mp visit
    obtain ⟨q,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp after
    have div:=List.nodup_append.mp simple
    have ready:=ih prior div.1 old
    cases q with
    | false=>exact ready
    | true=>exact List.nodup_cons.mpr ⟨fun h=>div.2.2 x (replay_inputs rate xs prior old x h) x (by simp) rfl,ready⟩

theorem replay_buffer (c : CopyCode n k cap b) (g : Fin k) (i : ℕ) (s : Frame n k cap b)
    (q : List (Record n)) (f : Frame n k cap b)
    (ref : ∀bits x,c.ref g bits x=beforeHit g.val bits)
    (allowed : (q,f)∈(tracedEntry c (.reference g i) s).support) :
    q.Nodup ∧ ∀x∈q,StoredBefore s.boxes g.val x := by
  obtain ⟨hits,pick,eq⟩:=(PMF.mem_support_map_iff _ _ _).mp allowed
  have e : hits=q:=congrArg Prod.fst eq
  subst q
  let orig:=(visible c s g).filter (surviving s.censors[g.val])
  have simple : orig.Nodup:=((dedup_simple _).filter _).filter _
  refine ⟨replay_simple (c.referenceRate g i) orig hits simple pick,?_⟩
  intro x hx
  obtain ⟨parent,_⟩:=List.mem_filter.mp (replay_inputs (c.referenceRate g i) orig hits pick x hx)
  obtain ⟨_,older⟩:=List.mem_filter.mp parent
  rw [ref] at older;obtain ⟨j,jd,got⟩:=(before_iff ..).mp older
  exact ⟨j,jd,by simpa [knownTags] using got⟩

theorem entry_buffer (c : CopyCode n k cap b) (s : Frame n k cap b) (w : Window k)
    (hits : List (Record n)) (f : Frame n k cap b) (clean : BufferState c s)
    (v : Record n→Vector Bool k) (U : Finset (Record n))
    (ref : ∀g bits x,c.ref g bits x=beforeHit g.val bits)
    (small : ∀g i,w=.reference g i→(tagged s.boxes v g.val U).card≤cap)
    (allowed : (hits,f)∈(tracedEntry c w s).support) :
    replayRoom c s w f ∧ BufferState c f := by
  have state : f=chosenBoundary c s hits w:=chosen_boundary c s w (hits,f) allowed
  rw [state]
  cases w with
  | mark g=>exact ⟨trivial,clean⟩
  | reference g i=>
    obtain ⟨nd,all⟩:=replay_buffer c g i s hits f (ref g) allowed
    have sub : hits.toFinset⊆tagged s.boxes v g.val U:=fun x m' =>(all x (List.mem_toFinset.mp m')).in_tagged v U
    have len : hits.length≤cap:=by rw [←List.toFinset_card_of_nodup nd];exact (card_le_card sub).trans (small g i rfl)
    refine ⟨⟨hits,len,rfl⟩,?_⟩
    intro j p buf eq
    change (groupMap c g s.scratch _)[j.val]=_ at eq
    rw [groupMap_at] at eq
    by_cases x : c.group j=g
    · rw [if_pos x] at eq
      cases prior : s.scratch[j.val] with
      | frozen a=>simp [prior,replaySlot,len] at eq;obtain ⟨rfl,rfl⟩:=eq;exact ⟨nd,fun y hy=>x ▸ all y hy⟩
      | reference _ _ | candidates _ _ _ _ | degrees _ _ _ _ | stopped=>simp [prior,replaySlot] at eq
    · rw [if_neg x] at eq;exact clean j p buf eq
  | candidates g i|degrees g i|close g i|freeze g i=>
    refine ⟨trivial,?_⟩
    intro j p buf eq
    change (groupMap c g s.scratch _)[j.val]=_ at eq
    rw [groupMap_at] at eq
    by_cases x : c.group j=g
    · rw [if_pos x] at eq
      cases prior : s.scratch[j.val] <;> simp [prior,openCandidates,openDegrees,completeStage] at eq
      all_goals rename_i st box;cases box <;> contradiction
    · rw [if_neg x] at eq;exact clean j p buf eq

end MatchingPTAS.CausalCall
