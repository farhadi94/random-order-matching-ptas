import MatchingPTAS.SamplingCapacityState

noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver UnknownLength
open scoped Classical
variable {n k cap b : ℕ}

def readsSlot (c : CopyCode n k cap b) (s : Frame n k cap b) (w : Option (Window k)) (bits : Vector Bool k)
    (x : Record n) (j : Fin k) : Bool :=
  match w with
  | some (.reference g _)=>decide (c.group j=g) && c.ref g bits x && surviving s.censors[g.val] x
  | some (.candidates g _) | some (.degrees g _)=>decide (c.group j=g) && c.candidate s.colors j bits x
  | _=>false

theorem scratch_on_arrival (c : CopyCode n k cap b) (s : Frame n k cap b) (w : Option (Window k))
    (bits : Vector Bool k) (x : Record n) (j : Fin k) :
    (applyPhysical c w s bits x).scratch[j.val]=onArrival s.scratch[j.val] (readsSlot c s w bits x j) x := by
  cases w with
  | none=>rfl
  | some w=>cases w with
    | mark g=>simp [applyPhysical,readsSlot,onArrival];split <;> rfl
    | freeze _ _ | close _ _=>rfl
    | reference g i|candidates g i|degrees g i=>
      by_cases h : c.group j=g <;> simp [applyPhysical,readsSlot,groupMap_at,h,onArrival]

theorem simple_offer (q : Box (Record n) cap) (x : Record n) (old : q.rows.Nodup) (fresh : x∉q.rows) :
    (q.offer x).rows.Nodup := by
  cases q with
  | stopped=>simp [Box.offer,Box.rows]
  | live xs small=>by_cases fits : xs.length<cap <;> simp [Box.offer,Box.rows,fits] at * <;> simp_all

theorem offer_subset (q : Box (Record n) cap) (x y : Record n) (hy : y∈(q.offer x).rows) : y=x ∨ y∈q.rows := by
  cases q with
  | stopped=>simp [Box.offer,Box.rows] at hy
  | live xs small=>by_cases fits : xs.length<cap <;> simp [Box.offer,Box.rows,fits] at * <;> simp_all

theorem reference_source {G : GraphInput n} {c : CopyCode n k cap b} {s : Frame n k cap b} {U : Finset (Record n)}
    (w : Option (Window k)) (v : Record n→Vector Bool k) (x : Record n) (here : x∈U)
    (bank : BankState G s.boxes U) (clean : BufferState c s)
    (live : ∀j : Fin k,isStopped s.boxes[j.val]=false)
    (room : ∀j : Fin k,(v x)[j.val]=true→s.boxes[j.val].rows.length<cap)
    (tag : ∀(j : Fin k) p buf,s.scratch[j.val]=.reference p buf → readsSlot c s w (v x) x j=true → beforeHit (c.group j).val (v x)=true) :
    BufferState c (applyPhysical c w s (v x) x) := by
  intro j p buf arrived
  rw [scratch_on_arrival] at arrived
  have oldBox : (applyPhysical c w s (v x) x).boxes=saveVotes s.boxes (v x) x:=physical_boxes ..
  rw [oldBox]
  by_cases yes : readsSlot c s w (v x) x j=true
  · cases q : s.scratch[j.val] with
    | reference prior prev=>
      simp only [q,onArrival,yes,Bool.not_true,Bool.false_eq_true,if_false,WorkSlot.reference.injEq] at arrived
      obtain ⟨rfl,rfl⟩:=arrived
      obtain ⟨distinct,stored⟩:=clean j prior prev q
      have fresh : x∉prev.rows:=by
        intro hx;obtain ⟨h,_,held⟩:=stored x hx;exact (bank.held h x held).2 here
      refine ⟨simple_offer prev x distinct fresh,?_⟩
      intro y hy;rcases offer_subset prev x y hy with rfl|before
      · exact stored_now v live room (tag j prior prev q yes)
      · exact stored_after v live room (stored y before)
    | frozen _ | stopped | degrees _ _ _ _ | candidates _ _ _ _=>simp [q,onArrival,yes] at arrived
  · have stayed : s.scratch[j.val]=.reference p buf:=by simpa [onArrival,yes] using arrived
    obtain ⟨distinct,stored⟩:=clean j p buf stayed
    exact ⟨distinct,fun y h=>stored_after v live room (stored y h)⟩

def arrivalMode (phase : Fin k→PhaseMode) (w : Option (Window k)) : Prop :=
  match w with
  | some (.candidates g _)=>phase g=.candidate
  | some (.degrees g _)=>phase g=.degree
  | _=>True

theorem reference_tag (c : CopyCode n k cap b) (s : Frame n k cap b) (phase : Fin k→PhaseMode)
    (w : Option (Window k)) (bits : Vector Bool k) (x : Record n) (shape : ValidModes c s phase)
    (ref : ∀g b y,c.ref g b y=beforeHit g.val b) (mode : arrivalMode phase w) :
    ∀(j : Fin k) p buf,s.scratch[j.val]=.reference p buf → readsSlot c s w bits x j=true → beforeHit (c.group j).val bits=true := by
  intro j p buf on yes
  cases w with
  | none=>contradiction
  | some w=>cases w with
    | reference g i=>
      simp only [readsSlot,Bool.and_eq_true,decide_eq_true_eq] at yes
      rw [yes.1.1,←ref g bits x];exact yes.1.2
    | candidates g i|degrees g i=>
      have hg : c.group j=g:=(of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1)
      have st:=(shape j).1
      rw [on,hg] at st
      change phase g=_ at mode
      rw [mode] at st
      cases buf <;> simp [modeOf] at st
    | mark _ | freeze _ _ | close _ _=>simp [readsSlot] at yes

end MatchingPTAS.CausalCall
