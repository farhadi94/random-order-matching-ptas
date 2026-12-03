import MatchingPTAS.SamplingPhysicalPriceStage
import MatchingPTAS.CausalProspectiveRows

/-! The physical training arrays for one selected slot through complete
windows. All original-edge votes are fixed during these windows. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Resources SamplingDriver
open scoped Classical
variable {n k cap b : ℕ}

inductive ReadKind | reference | candidates | degrees

def ReadKind.window (a : ReadKind) (g : Fin k) (i : ℕ) : Window k :=
  match a with | .reference=>.reference g i | .candidates=>.candidates g i | .degrees=>.degrees g i

def ReadKind.recognizes (a : ReadKind) (c : CopyCode n k cap b) (j : Fin k) (f : Frame n k cap b)
    (votes : Record n→Vector Bool k) (x : Record n) : Bool :=
  match a with
  | .reference=>c.ref (c.group j) (votes x) x && surviving f.censors[(c.group j).val] x
  | .candidates | .degrees=>c.candidate f.colors j (votes x) x

def frameRows (c : CopyCode n k cap b) (w : Window k) (votes : Record n→Vector Bool k)
    (xs : List (Record n)) (f : Frame n k cap b) :=
  xs.foldl (fun s x=>applyPhysical c (some w) s (votes x) x) f

theorem read_arrays (a : ReadKind) (c : CopyCode n k cap b) (j : Fin k) (i : ℕ)
    (votes : Record n→Vector Bool k) (xs : List (Record n)) (f : Frame n k cap b) :
    let out:=frameRows c (a.window (c.group j) i) votes xs f
    out.colors=f.colors ∧ out.policies=f.policies ∧ out.censors=f.censors ∧
    out.boxes=advance f.boxes votes xs ∧
    out.scratch[j.val]=readPhase (a.recognizes c j f votes) xs f.scratch[j.val] := by
  induction xs generalizing f with
  | nil=>exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons x xs ih=>
    let nxt:=applyPhysical c (some (a.window (c.group j) i)) f (votes x) x
    have h:=ih nxt
    have const : a.recognizes c j nxt votes=a.recognizes c j f votes := by cases a <;> rfl
    have arr : nxt.scratch[j.val]=onArrival f.scratch[j.val] (a.recognizes c j f votes x) x := by
      cases a <;> simp [nxt,ReadKind.window,ReadKind.recognizes,applyPhysical]
    have censor : nxt.censors=f.censors := by cases a <;> rfl
    have keep:=freeze_fields c (some (a.window (c.group j) i)) f (votes x) x
    exact ⟨h.1.trans keep.1,h.2.1.trans keep.2,h.2.2.1.trans censor,
      h.2.2.2.1.trans (by rw [show nxt.boxes=saveVotes f.boxes (votes x) x from physical_boxes ..];rfl),
      h.2.2.2.2.trans (by rw [const,arr];rfl)⟩

def chosenBoundary (c : CopyCode n k cap b) (f : Frame n k cap b) (hits : List (Record n)) :
    Window k→Frame n k cap b
  | .mark g=>{f with censors:=f.censors.set g.val (killedBy hits)}
  | .reference g _=>{f with scratch:=groupMap c g f.scratch (fun _ s=>replaySlot s hits)}
  | .candidates g i=>{f with scratch:=groupMap c g f.scratch (fun j s=>
      openCandidates i (c.score f.colors f.censors f.boxes j i) s)}
  | .degrees g _=>{f with scratch:=groupMap c g f.scratch (fun _ s=>openDegrees s)}
  | .close g i=>{f with scratch:=groupMap c g f.scratch (fun j s=>completeStage i (c.degreeLimit j i) s)}
  | .freeze g N=>
    {f with
      policies:=groupMap c g f.policies (fun j _=>frozenStatus f.scratch[j.val] N)
      scratch:=groupMap c g f.scratch (fun _ _=>.frozen ⟨Vector.replicate n 0,Vector.replicate n 0,Vector.replicate n false⟩)}

theorem chosen_boundary (c : CopyCode n k cap b) (f : Frame n k cap b) (w : Window k)
    (out : List (Record n)×Frame n k cap b) (h : out∈(tracedEntry c w f).support) :
    out.2=chosenBoundary c f out.1 w := by
  cases w with
  | mark g | reference g i=>
    obtain ⟨hits,_,rfl⟩:=(PMF.mem_support_map_iff _ _ _).mp h
    rfl
  | candidates g i | degrees g i | close g i | freeze g i=>
    simp only [tracedEntry,enterWindow,PMF.pure_map,PMF.mem_support_pure_iff] at h
    subst out;rfl

structure StageRecords (n : ℕ) where
  replay : List (Record n)
  first : List (Record n)
  second : List (Record n)
  third : List (Record n)

def StageRecords.read (s : StageRecords n) (c : CopyCode n k cap b) (j : Fin k) (i : ℕ)
    (f : Frame n k cap b) (vote : Record n→Vector Bool k) : Frame n k cap b :=
  let g:=c.group j
  let first:=frameRows c (.reference g i) vote s.first (chosenBoundary c f s.replay (.reference g i))
  let second:=frameRows c (.candidates g i) vote s.second (chosenBoundary c first [] (.candidates g i))
  let third:=frameRows c (.degrees g i) vote s.third (chosenBoundary c second [] (.degrees g i))
  chosenBoundary c third [] (.close g i)

def StageRecords.observed (s : StageRecords n) (c : CopyCode n k cap b) (j : Fin k)
    (f : Frame n k cap b) (vote : Record n→Vector Bool k) :=
  (s.first.filter (ReadKind.reference.recognizes c j f vote)).reverse++s.replay

def StageRecords.batch (s : StageRecords n) (c : CopyCode n k cap b) (j : Fin k)
    (f : Frame n k cap b) (vote : Record n→Vector Bool k) : Batch n :=
  ⟨((s.observed c j f vote).map Record.edge).toFinset,
    (s.second.filter (ReadKind.candidates.recognizes c j f vote)).map Record.edge,
    (s.third.filter (ReadKind.degrees.recognizes c j f vote)).map Record.edge⟩

theorem stage_arrays (c : CopyCode n k cap b) (cfg : Config n) (j : Fin k) (i : ℕ)
    (f : Frame n k cap b) (s : StageRecords n) (vote : Record n→Vector Bool k) (prior : State n)
    (beginning : f.scratch[j.val]=.frozen prior) (room : (s.observed c j f vote).length≤cap)
    (limit : c.degreeLimit j i=cfg.degreeLimit i)
    (score : ∀v,c.score f.colors f.censors (advance f.boxes vote s.first) j i (s.observed c j f vote) v=
      cfg.size i*refEstimate cfg i (s.batch c j f vote).reference v) :
    (s.read c j i f vote).scratch[j.val]=.frozen (step cfg i prior (s.batch c j f vote)) := by
  let g:=c.group j
  let r:=chosenBoundary c f s.replay (.reference g i)
  let h:=frameRows c (.reference g i) vote s.first r
  let op:=chosenBoundary c h [] (.candidates g i)
  let q:=frameRows c (.candidates g i) vote s.second op
  let od:=chosenBoundary c q [] (.degrees g i)
  let z:=frameRows c (.degrees g i) vote s.third od
  have H:=read_arrays .reference c j i vote s.first r
  have Q:=read_arrays .candidates c j i vote s.second op
  have Z:=read_arrays .degrees c j i vote s.third od
  have hcol : h.colors=f.colors:=H.1
  have hcen : h.censors=f.censors:=H.2.2.1
  have hbox : h.boxes=advance f.boxes vote s.first:=H.2.2.2.1
  have qcol : q.colors=f.colors:=Q.1.trans hcol
  have room' : (s.first.filter (ReadKind.reference.recognizes c j f vote)).length+s.replay.length≤cap := by
    simpa [StageRecords.observed] using room
  have rs : r.scratch[j.val]=.reference prior (.live s.replay (by omega)) := by
    simp [r,g,chosenBoundary,beginning,replaySlot,show s.replay.length≤cap by omega]
  have hs : h.scratch[j.val]=readPhase (ReadKind.reference.recognizes c j f vote) s.first
      (.reference prior (.live s.replay (by omega))) := by
    rw [←rs];exact H.2.2.2.2
  have os : op.scratch[j.val]=openCandidates i (c.score f.colors f.censors (advance f.boxes vote s.first) j i)
      h.scratch[j.val] := by simp [op,chosenBoundary,g,hcol,hcen,hbox]
  have qs : q.scratch[j.val]=readPhase (ReadKind.candidates.recognizes c j f vote) s.second op.scratch[j.val] := by
    have same : ReadKind.candidates.recognizes c j op vote=ReadKind.candidates.recognizes c j f vote := by
      funext x;change c.candidate h.colors j (vote x) x=_;rw [hcol];rfl
    rw [←same];exact Q.2.2.2.2
  have ds : od.scratch[j.val]=openDegrees q.scratch[j.val] := by simp [od,chosenBoundary,g]
  have zs : z.scratch[j.val]=readPhase (ReadKind.degrees.recognizes c j f vote) s.third od.scratch[j.val] := by
    have same : ReadKind.degrees.recognizes c j od vote=ReadKind.degrees.recognizes c j f vote := by
      funext x;change c.candidate q.colors j (vote x) x=_;rw [qcol];rfl
    rw [←same];exact Z.2.2.2.2
  change (chosenBoundary c z [] (.close g i)).scratch[j.val]=_
  simp only [chosenBoundary,groupMap_at,show c.group j=g from rfl,if_true,limit]
  rw [zs,ds,qs,os,hs]
  exact physical_stage cfg i prior s.replay s.first s.second s.third _ _ _ _ room' score

end MatchingPTAS.CausalCall
