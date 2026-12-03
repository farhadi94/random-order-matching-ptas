import MatchingPTAS.CausalMarkJournal
import MatchingPTAS.CausalJournalPath
import MatchingPTAS.CausalPriceSchedule
import MatchingPTAS.CausalOuterMarkLaw

/-! A group writes its marker once. The original-edge marker recovered at
end of stream agrees with the marked archive at the start of the group,
including when fresh outer colors were revealed immediately afterwards. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources Finset PrefixOrders UnknownLength
open scoped Classical
variable {n k cap b m D : ℕ}

def otherWindow (g : Fin k) : Op (Window k) (Record n)→Prop
  | .boundary w | .arrival (some w) _=>w≠.mark g
  | .arrival none _=>True

private theorem rows_other (c : CopyCode n k cap b) (g : Fin k) (e : PhysicalEvent n k cap b)
    (other : otherWindow g e.step) : markerRows c g e=[] := by
  obtain ⟨op,hits,bits,f,v⟩:=e
  cases op with
  | boundary w=>cases w <;> simp_all [markerRows,otherWindow]
  | arrival w x=>
    cases w with
    | none=>rfl
    | some w=>cases w <;> cases bits <;> simp_all [markerRows,otherWindow]

theorem marker_unchanged (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (g : Fin k)
    (ops : List (Op (Window k) (Record n))) (h out : FullHistory n k cap b)
    (free : ∀op∈ops,otherWindow g op) (run : out∈(ticketOps c guard D id tab ops h).support) :
    journalMarks c g out=journalMarks c g h := by
  obtain ⟨s⟩:=execution_slice c guard id tab ops h out run
  have ignored : ∀e∈s.rows,markerRows c g e=[]:=by
    intro e he;exact rows_other c g e (free _ (s.steps ▸ List.mem_map_of_mem he))
  have nil (es : List (PhysicalEvent n k cap b)) (all : ∀e∈es,markerRows c g e=[]) :
      es.flatMap (markerRows c g)=[] := by
    induction es with
    | nil=>rfl
    | cons e es ih=>simp [all _ List.mem_cons_self,ih (fun v hv=>all v (List.mem_cons_of_mem _ hv))]
  simp [journalMarks,s.journal,nil _ ignored]

theorem calendar_prefix_witness (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (ss : List (Window k×Request)) (s out : Position n k cap b)
    (run : out∈(physicalRequests c guard D id tab ss s).support) :
    ∃p∈(prefixTape id ss s.2).support,out.2=p.2 ∧ out.1∈(ticketOps c guard D id tab p.1 s.1).support := by
  rw [physicalRequests,prefix_ops_fixed] at run
  obtain ⟨p,hp,go⟩:=(PMF.mem_support_bind_iff _ _ _).mp run
  obtain ⟨h,hh,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp go
  exact ⟨p,hp,rfl,by simpa only [staticRun,PMF.pure_bind] using hh⟩

theorem calendar_tail_witness (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (ss : List (Window k×Request)) (s : Position n k cap b)
    (z : Master n k cap b m D)
    (run : z∈((physicalRequests c guard D id tab ss s).bind (finishMaster c guard D id tab)).support) :
    ∃p∈(prefixTape id ss s.2).support,∃xs∈orders p.2,
      z.2∈(ticketOps c guard D id tab (p.1++xs.map (.arrival none)) s.1).support := by
  obtain ⟨y,hy,done⟩:=(PMF.mem_support_bind_iff _ _ _).mp run
  obtain ⟨p,hp,eq,top⟩:=calendar_prefix_witness c guard id tab ss s y hy
  obtain ⟨xs,ys,tail⟩:=(PMF.mem_support_bind_iff _ _ _).mp done
  obtain ⟨last,hl,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp tail
  refine ⟨p,hp,xs,eq ▸ (PMF.mem_support_uniformOfFinset_iff _ _).mp ys,?_⟩
  have go : last∈(staticRun c guard D id tab (p.1++xs.map (.arrival none)) (PMF.pure s.1)).support:=by
    rw [static_append,staticRun]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨y.1,by simpa only [staticRun,PMF.pure_bind] using top,by simpa only [staticTail,staticRun,PMF.pure_bind] using hl⟩
  simpa only [staticRun,PMF.pure_bind] using go

theorem marker_free_tape (id : Edge n↪Fin m) (ss : List (Window k×Request)) (g : Fin k)
    (fresh : .mark g∉ss.map Prod.fst) (U : Finset (Record n)) (p) (hp : p∈(prefixTape id ss U).support) :
    ∀op∈p.1,otherWindow g op := by
  intro op seen
  obtain ⟨w,hw,rfl|⟨x,rfl⟩⟩:=on_prefix_tape id ss U p hp op seen <;>
    exact fun eq=>fresh (eq ▸ hw)

theorem marker_free_prefix (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (ss : List (Window k×Request)) (g : Fin k)
    (fresh : .mark g∉ss.map Prod.fst) (s out : Position n k cap b) (run : out∈(physicalRequests c guard D id tab ss s).support) :
    journalMarks c g out.1=journalMarks c g s.1 := by
  obtain ⟨p,hp,_,path⟩:=calendar_prefix_witness c guard id tab ss s out run
  exact marker_unchanged c guard id tab g p.1 s.1 out.1 (marker_free_tape id ss g fresh s.2 p hp) path

theorem marker_free_tail (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool)
    (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D) (ss : List (Window k×Request)) (g : Fin k)
    (fresh : .mark g∉ss.map Prod.fst) (s : Position n k cap b) (z : Master n k cap b m D)
    (run : z∈((physicalRequests c guard D id tab ss s).bind (finishMaster c guard D id tab)).support) :
    journalMarks c g z.2=journalMarks c g s.1 := by
  obtain ⟨p,hp,xs,_,path⟩:=calendar_tail_witness c guard id tab ss s z run
  apply marker_unchanged c guard id tab g _ _ _ _ path
  intro u hu;rcases List.mem_append.mp hu with a|a
  · exact marker_free_tape id ss g fresh s.2 p hp u a
  · obtain ⟨x,_,rfl⟩:=List.mem_map.mp a;trivial

end MatchingPTAS.CausalCall
