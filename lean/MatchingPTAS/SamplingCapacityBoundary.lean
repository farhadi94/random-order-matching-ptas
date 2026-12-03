import MatchingPTAS.SamplingCapacityArrival
import MatchingPTAS.SamplingCapacityGrowth

noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver UnknownLength
open scoped Classical
variable {n k cap b m D : ℕ}

theorem no_rule_vote (c : CopyCode n k cap b) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (s : Frame n k cap b) (j : Fin k) (causal : readsEarlier (c.candidate s.colors)) (off : s.policies[j.val]=none)
    (x : Record n) : (promisedVotes c s D id tab x)[j.val]=false := by
  unfold promisedVotes
  rw [vote_coordinate _ causal _ _ _ _,off]
  rfl

theorem unaltered_votes (c : CopyCode n k cap b) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (s : Frame n k cap b) (g : Fin k) (N : ℕ) (j : Fin k) (apart : c.group j≠g)
    (causal : readsEarlier (c.candidate s.colors))
    (order : ∀u : Fin k,u.val<g.val→c.group u≠g) (cold : j.val<g.val ∨ s.policies[j.val]=none)
    (x : Record n) :
    let f:=chosenBoundary c s [] (.freeze g N)
    (promisedVotes c f D id tab x)[j.val]=(promisedVotes c s D id tab x)[j.val] := by
  intro f
  rcases cold with before|off
  · apply older_tickets_preserved D g.val (c.candidate s.colors) causal f.policies s.policies x (tab (id x.edge)) (tab (id x.edge)) _ (fun _ _=>rfl) j before
    intro u low;simp [f,chosenBoundary,order u low]
  · have inactive : f.policies[j.val]=none:=by simp [f,chosenBoundary,apart,off]
    rw [no_rule_vote c id tab f j causal inactive,no_rule_vote c id tab s j causal off]

def BirthSize (c : CopyCode n k cap b) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (limit : Fin k→ℕ) (U : Finset (Record n)) (s : Frame n k cap b) (w : Window k)
    (fresh : Frame n k cap b) : Prop :=
  ∀g N,w=.freeze g N→∀j : Fin k,c.group j=g→s.boxes[j.val].rows=[] ∧
    (edgeSet (U.filter (fun x=>(promisedVotes c fresh D id tab x)[j.val]))).card≤limit j

theorem capacity_boundary (G : GraphInput n) (c : CopyCode n k cap b) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (limit : Fin k→ℕ) (U : Finset (Record n)) (s : Frame n k cap b) (phase : Fin k→PhaseMode)
    (w : Window k) (hits : List (Record n)) (f : Frame n k cap b)
    (causal : readsEarlier (c.candidate s.colors)) (ref : ∀g q y,c.ref g q y=beforeHit g.val q)
    (order : ∀j : Fin k,(c.group j).val≤j.val)
    (cal : ∀g i,w=.reference g i→∃j : Fin k,c.group j=g)
    (freshGroup : ∀g N,w=.freeze g N→∀j : Fin k,g.val≤j.val→s.policies[j.val]=none)
    (sparse : ReferenceFits G c limit) (ready : ValidModes c s phase) (saved : GuardStore G c id tab limit U s)
    (modes : ∀m,sourceMode w=some m→phase (modeGroup w)=m)
    (allow : (hits,f)∈(tracedEntry c w s).support)
    (birth : shapeGuard f=true→BirthSize c id tab limit U s w f) :
    ValidModes c f (afterMode phase w) ∧ GuardStore G c id tab limit U f := by
  let vote:=promisedVotes c s D id tab
  have room (g) (i) (eq : w=.reference g i) : (tagged s.boxes vote g.val U).card≤cap:=by
    obtain ⟨j,rfl⟩:=cal g i eq;exact (sparse s vote U saved.bank saved.sizes j).le
  have entry:=entry_buffer c s w hits f saved.buffers vote U ref room allow
  have active : f∈(enterWindow c w s).support:=by rw [←traced_entry_project];exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(hits,f),allow,rfl⟩
  have shape:=live_entry c w s f phase ready modes active entry.1
  have paid:=birth (decide_eq_true (modes_shape c f _ shape))
  have exactF : f=chosenBoundary c s hits w:=chosen_boundary c s w (hits,f) allow
  have boxes : f.boxes=s.boxes:=by rw [exactF];cases w <;> rfl
  refine ⟨shape,?_,entry.2,?_⟩
  · rw [boxes];exact saved.bank
  · intro j;rw [exactF]
    cases w with
    | freeze g N=>
      by_cases on : c.group j=g
      · obtain ⟨empty,small⟩:=paid g N rfl j on
        rw [exactF,named_records_card G _ ((filter_subset ..).trans saved.bank.input)] at small
        change (slotRecords s.boxes _ U j).card≤_
        simpa only [slotRecords,empty,List.toFinset_nil,empty_union] using small
      · have low : j.val<g.val ∨ s.policies[j.val]=none:=by by_cases h:j.val<g.val;exact Or.inl h;exact Or.inr (freshGroup g N rfl j (by omega))
        have unchanged:=unaltered_votes c id tab s g N j on causal (fun u hu eq=>by have le:=order u;rw [eq] at le;omega) low
        have eq : slotRecords (chosenBoundary c s hits (.freeze g N)).boxes
            (promisedVotes c (chosenBoundary c s hits (.freeze g N)) D id tab) U j=slotRecords s.boxes vote U j:=by
          unfold slotRecords
          congr 1;ext x;simp only [mem_filter];exact and_congr_right (fun _=>by exact Iff.of_eq (congrArg (fun z : Bool=>z=true) (unchanged x)))
        rw [eq];exact saved.sizes j
    | mark _|reference _ _|candidates _ _|degrees _ _|close _ _=>exact saved.sizes j

end MatchingPTAS.CausalCall
