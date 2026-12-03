import MatchingPTAS.CausalJournalCounts
import MatchingPTAS.CausalEmptyWindow

/-! The first marking and freezing boundaries of a given price group are
located in the full execution even when an unrelated later call stops. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset
open scoped Classical
variable {n k cap b m D : ℕ}

theorem initial_log (colors : PMF (Vector (Finset (Fin n)) b)) (guard : Frame n k cap b→Bool)
    (h : FullHistory n k cap b) (start : h∈(tracedStart colors guard).support) : h.reverseEvents=[]:=by
  obtain ⟨χ,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp start;rfl

private theorem misses (es : List (PhysicalEvent n k cap b)) (w : Window k)
    (none : w∉es.filterMap (fun e=>controlOf e.step)) : ∀e∈es,e.step≠.boundary w:=by
  intro e he eq
  exact none (List.mem_filterMap.mpr ⟨e,he,by rw [eq];rfl⟩)

theorem observed_freeze (G : GraphInput n) (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (t patched : Fin m→EdgeTicket k D) (earlier : List (Window k×Request))
    (g j : Fin k) (N : ℕ) (rate : ℚ) (den : ℕ→ℕ) (h : FullHistory n k cap b) (start : h.reverseEvents=[])
    (s mid done : Position n k cap b) (z : Master n k cap b m D) (recipe : TestRecipe k b) (w : Edge n→ℕ)
    (untouched : .mark g∉earlier.map Prod.fst)
    (past : s∈(physicalRequests c guard D id t earlier (h,G.records)).support)
    (training : mid∈(physicalRequests c guard D id t (trainRequests g rate den N) s).support)
    (freeze : done∈(physicalRequests c guard D id patched [(.freeze g N,.boundary)] mid).support)
    (extension : ∃es,z.2.reverseEvents.reverse=done.1.reverseEvents.reverse++es) :
    recordedCertificate G c id g j N recipe w z=
      s.1.current.bind (fun f=>done.1.current.map (fun last=>atFreeze c id z.1 g j recipe w f last s.2 done.2)) := by
  obtain ⟨old⟩:=requests_interval G c guard id t earlier (h,G.records) s past
  obtain ⟨body⟩:=requests_interval G c guard id t (trainRequests g rate den N) s mid training
  have seen : s.1.reverseEvents.reverse=old.events:=by simpa [start] using old.journal
  have records : unreadAt G s.1.reverseEvents.reverse=s.2:=
    interval_unread G _ _ _ old (by simp [unreadAt,start])
  have recMid:=interval_unread G _ _ _ body records
  have rest:=control_witness c guard D id patched (.freeze g N) mid done freeze
  obtain ⟨fin,finLog,finStep,_,finEnd⟩:=boundary_event c guard (.freeze g N) mid.1 done.1 rest.2
  obtain ⟨after,ext⟩:=extension
  cases bl : body.events with
  | nil=>have first:=body.firstOp;rw [bl] at first;contradiction
  | cons mark more=>
    have markEq : mark.step=.boundary (.mark g):=by
      have first:=body.firstOp;rw [bl] at first;exact Option.some.inj first
    have entry:mark.before=s.1.current:=by
      have chain:=body.startEnd;rw [bl] at chain;cases chain with | step x _=>exact x
    have early:=misses old.events (.mark g) (old.boundaries ▸ untouched)
    have noFinish: .freeze g N∉body.events.filterMap (fun e=>controlOf e.step):=by
      rw [body.boundaries];intro bad
      have impossible:=train_cold g rate den N _ bad;contradiction
    have middle:=misses body.events (.freeze g N) noFinish
    have noMid : ∀e∈more,e.step≠.boundary (.freeze g N):=by
      intro e yes;exact middle e (bl ▸ List.mem_cons_of_mem mark yes)
    have read : mid.1.reverseEvents.reverse=old.events++mark::more:=by rw [body.journal,seen,bl]
    have log : z.2.reverseEvents.reverse=old.events++mark::(more++fin::after):=by
      rw [ext,finLog,List.reverse_cons,read];simp [List.append_assoc]
    have recOld:=seen ▸ records
    have recNow:=read ▸ recMid
    simp [recordedCertificate,log,find_boundary _ old.events mark _ early markEq,
      find_boundary _ more fin _ noMid finStep,entry,finEnd,recOld,recNow,rest.1,Option.map_eq_bind]

end MatchingPTAS.CausalCall
