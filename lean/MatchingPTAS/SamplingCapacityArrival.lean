import MatchingPTAS.CausalVoteCoordinate
import MatchingPTAS.SamplingCapacityRead
import MatchingPTAS.SamplingCapacityReplay

noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources SamplingDriver UnknownLength
open scoped Classical
variable {n k cap b m D : ℕ}

structure GuardStore (G : GraphInput n) (c : CopyCode n k cap b) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (limit : Fin k→ℕ) (U : Finset (Record n)) (s : Frame n k cap b) : Prop where
  bank : BankState G s.boxes U
  buffers : BufferState c s
  sizes : ∀j,(slotRecords s.boxes (promisedVotes c s D id tab) U j).card≤limit j

theorem initial_store (G : GraphInput n) (c : CopyCode n k cap b) (id : Edge n↪Fin m)
    (tab : Fin m→EdgeTicket k D) (limit : Fin k→ℕ) (colors : Vector (Finset (Fin n)) b)
    (causal : readsEarlier (c.candidate colors)) :
    GuardStore G c id tab limit G.records (emptyFrame colors) := by
  let f : Frame n k cap b:=emptyFrame colors
  refine ⟨⟨Subset.rfl,?_,?_⟩,?_,?_⟩
  · simp [emptyFrame,Box.rows]
  · simp [emptyFrame,Box.rows]
  · intro j p buf h;simp [emptyFrame] at h
  · intro j
    have off (x : Record n) : (promisedVotes c f D id tab x)[j.val]=false:=by
      unfold promisedVotes
      rw [vote_coordinate (c.candidate f.colors) causal f.policies x _ j]
      simp [f,emptyFrame]
    change (slotRecords f.boxes (promisedVotes c f D id tab) G.records j).card≤_
    have clear : G.records.filter (fun x=>(promisedVotes c f D id tab x)[j.val]=true)=∅:=by ext x;simp [off]
    rw [slotRecords,clear,union_empty];simp [f,emptyFrame,Box.rows]

def ReferenceFits (G : GraphInput n) (c : CopyCode n k cap b) (limit : Fin k→ℕ) : Prop :=
  ∀(s : Frame n k cap b)(v : Record n→Vector Bool k)(U : Finset (Record n)),BankState G s.boxes U →
    (∀j,(slotRecords s.boxes v U j).card≤limit j) → ∀j : Fin k,(tagged s.boxes v (c.group j).val U).card<cap

theorem capacity_arrival (G : GraphInput n) (c : CopyCode n k cap b) (id : Edge n↪Fin m) (tab : Fin m→EdgeTicket k D)
    (limit : Fin k→ℕ) (U : Finset (Record n)) (s : Frame n k cap b) (phase : Fin k→PhaseMode)
    (w : Option (Window k)) (x : Record n) (read : x∈U) (mode : arrivalMode phase w)
    (ref : ∀g q y,c.ref g q y=beforeHit g.val q) (capacity : ∀j,limit j<cap) (sparse : ReferenceFits G c limit)
    (ready : ValidModes c s phase) (saved : GuardStore G c id tab limit U s) :
    let v:=promisedVotes c s D id tab
    let nxt:=applyPhysical c w s (v x) x
    ValidModes c nxt phase ∧ GuardStore G c id tab limit (U.erase x) nxt := by
  intro v nxt
  have live (j : Fin k):=(ready j).2
  have fits (j : Fin k) (_ : (v x)[j.val]=true) : s.boxes[j.val].rows.length<cap:=
    saved.bank.room v (fun u=>(saved.sizes u).trans_lt (capacity u)) j
  have temp : referenceRoom c s w (v x) x:=by
    intro j p buf eq _
    exact saved.buffers.room v U (sparse s v U saved.bank saved.sizes) j p buf eq
  have progress:=freeze_fields c w s (v x) x
  have same : promisedVotes c nxt D id tab=v:=by
    unfold v promisedVotes;rw [show nxt.colors=s.colors from progress.1,show nxt.policies=s.policies from progress.2]
  have bank : nxt.boxes=saveVotes s.boxes (v x) x:=physical_boxes ..
  refine ⟨live_physical c s w (v x) x phase ready fits temp,?_,?_,?_⟩
  · rw [bank];exact saved.bank.next v x read live fits
  · exact reference_source w v x read saved.bank saved.buffers live fits (reference_tag c s phase w (v x) x ready ref mode)
  · intro j;rw [same,bank,conserve_slot s.boxes v j x U read (live j) (fits j)];exact saved.sizes j

end MatchingPTAS.CausalCall
