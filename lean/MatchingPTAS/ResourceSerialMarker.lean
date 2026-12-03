import MatchingPTAS.ResourceSerialActualVotes
import MatchingPTAS.ResourceSerialGate

/-! A replayed original label is considered once; endpoint censors and old
reference rows are produced on that same fair word tape. -/
noncomputable section
namespace MatchingPTAS.Resources.Serial
open CausalCall
variable {n k v cap b t : ℕ}

def putEnds (ids : n≤2^v) (x : Record n) (old : Vertices n) :=
  let hi:=addVertex ids old x.edge.hi
  let lo:=addVertex ids hi.result x.edge.lo
  WithGates.mk lo.result (hi.gates+lo.gates)

theorem put_ends (ids : n≤2^v) (x : Record n) (old : Vertices n) :
    (putEnds ids x old).result.rows.toFinset=insert x.edge.lo (insert x.edge.hi old.rows.toFinset) ∧
    (putEnds ids x old).gates≤2*(n*(3*v)) := by
  obtain ⟨first,c⟩:=add_vertex ids old x.edge.hi
  obtain ⟨next,d⟩:=add_vertex ids (addVertex ids old x.edge.hi).result x.edge.lo
  exact ⟨next.trans (by rw [first]),(Nat.add_le_add c d).trans_eq (by ring)⟩

def markEndpoints (ids : n≤2^v) (xs : List (Record n)) :=
  gateStep (fun x old=>putEnds ids x old) xs ⟨[],by simp⟩ 0

theorem mark_endpoints (ids : n≤2^v) (xs : List (Record n)) :
    (markEndpoints ids xs).result.rows.toFinset=killedBy xs ∧
    (markEndpoints ids xs).gates≤xs.length*(2*(n*(3*v))) := by
  have aux (old : Vertices n) (spent : ℕ) :
      (gateStep (putEnds ids) xs old spent).result.rows.toFinset=old.rows.toFinset∪killedBy xs := by
    induction xs generalizing old spent with
    | nil=>simp [gateStep,killedBy]
    | cons x xs ih=>
      simp only [gateStep,ih,(put_ends ids x old).1]
      ext i;simp [killedBy]
  obtain ⟨_,bill⟩:=gate_step (putEnds ids) xs (⟨[],by simp⟩:Vertices n) 0 (2*(n*(3*v)))
    (fun x _ z=>(put_ends ids x z).2)
  exact ⟨by simpa [markEndpoints] using aux (⟨[],by simp⟩:Vertices n) 0,by simpa [markEndpoints] using bill⟩

theorem replay_path_length (p : ℚ) (xs : List (Record n)) (words : WordTape t) (visit : ℕ) :
    (fairPath (replayTree p xs) words visit).length≤xs.length := by
  have general (a : List (Record n)) : (fairPath
      (stepTree (fun _ _=>p) (fun x buf z=>if z then x::buf else buf) xs a) words visit).length≤xs.length+a.length := by
    induction xs generalizing a visit with
    | nil=>simp [stepTree,fairPath]
    | cons x xs ih=>
      simp only [stepTree,ratNode,fairPath,List.length_cons]
      split
      · apply (ih _ _).trans; simp;omega
      · apply (ih _ _).trans;omega
  simpa [replayTree] using general []

def entryReplay (ids : n≤2^v) (B : ℕ) (boxes : Vector (Box (Record n) cap) k) (g : Fin k)
    (oldCensor : Option (Vertices n)) :=
  let archive:=replayReference ids B boxes g
  match oldCensor with
  | none=>archive
  | some row=>let keep:=markedRows (survivesGate ids row) archive.result [] 0
              ⟨keep.result,archive.gates+keep.gates⟩

theorem entry_replay {B} (ids : n≤2^v) (base : CopyCode n k cap b) (D : ℕ)
    (pub : Vector (Finset (Fin n)) b→Fin k→Record n→Bool) (s : Frame n k cap b) (g : Fin k)
    (rows : Option (Vertices n)) (good : ∀j : Fin k,∀x∈s.boxes[j.val].rows,recordBound B x) :
    let selected:=visible (configured D base pub) s g
    let L:=k*cap
    let C:=6*v+6*B+4
    let run:=entryReplay ids B s.boxes g rows
    run.result=(match rows with | none=>selected | some row=>selected.filter (surviving row.rows.toFinset)) ∧
    run.result.length≤L ∧ run.gates≤L*(L*C+1)+L*(k*(cap*C+1)+k)+L*(2*(n*(3*v))+2) := by
  intro selected L C run
  obtain ⟨fromArchive,bill⟩:=replay_reference ids base D pub s g good
  have maxSeen : selected.length≤L:=(replay_rows_le (configured D base pub) s g).1
  cases rows with
  | none=> exact ⟨fromArchive,fromArchive ▸ maxSeen,bill.trans (Nat.le_add_right ..)⟩
  | some row=>
    obtain ⟨kept,filt⟩:=reference_filter ids row selected
    change (markedRows _ (replayReference ids B s.boxes g).result [] 0).result=_ ∧ _ ∧ _
    have same : (replayReference ids B s.boxes g).result=selected:=fromArchive
    change (_=_ ∧ (markedRows _ (replayReference ids B s.boxes g).result [] 0).result.length≤_ ∧
      (replayReference ids B s.boxes g).gates+(markedRows _ (replayReference ids B s.boxes g).result [] 0).gates≤_)
    rw [same,kept]
    exact ⟨rfl,(List.length_filter_le ..).trans maxSeen,Nat.add_le_add bill (filt.trans (Nat.mul_le_mul_right _ maxSeen))⟩

end MatchingPTAS.Resources.Serial
