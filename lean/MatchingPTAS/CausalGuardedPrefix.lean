import MatchingPTAS.CausalProspectiveRows
import MatchingPTAS.ResourceFrameGuard

/-! A nonstopped physical continuation already certifies that all earlier
boxes remained live. Consequently every earlier sparse reference is fixed
by the old columns and the unordered set of remaining original records
without a separate space or freshness assumption. -/
noncomputable section
namespace MatchingPTAS.CausalCall
open Finset Resources UnknownLength
open scoped Classical
variable {n k cap b m : ℕ}

private theorem row_offer {A : Type*} (box : Box A cap) (x y : A)
    (live : isStopped (box.offer x)=false) :
    y∈(box.offer x).rows ↔ y=x ∨ y∈box.rows := by
  cases box with
  | stopped=>simp [Box.offer,isStopped] at live
  | live old small=>
    by_cases room : old.length<cap
    · simp [Box.offer,room,Box.rows,List.mem_cons]
    · simp [Box.offer,room,isStopped] at live

private theorem saved_live (B : Vector (Box (Record n) cap) k) (f : Vector Bool k) (x : Record n)
    (j : Fin k) (endLive : isStopped ((saveVotes B f x)[j.val])=false) : isStopped B[j.val]=false := by
  cases eq : B[j.val] with
  | live xs h=>rfl
  | stopped=>cases bit : f[j.val] <;> simp [saveVotes,eq,bit,Box.offer,isStopped] at endLive

private theorem earlier_live (B : Vector (Box (Record n) cap) k) (f : Record n→Vector Bool k)
    (xs : List (Record n)) (j : Fin k) (alive : isStopped ((advance B f xs)[j.val])=false) :
    isStopped B[j.val]=false := by
  induction xs generalizing B with
  | nil=>exact alive
  | cons x xs ih=>exact saved_live B (f x) x j (ih _ alive)

theorem live_advanced_row (B : Vector (Box (Record n) cap) k) (f : Record n→Vector Bool k)
    (xs : List (Record n)) (j : Fin k) (alive : isStopped ((advance B f xs)[j.val])=false)
    (y : Record n) :
    y∈((advance B f xs)[j.val]).rows ↔ y∈B[j.val].rows ∨ y∈xs ∧ (f y)[j.val] := by
  induction xs generalizing B with
  | nil=>simp [advance]
  | cons x xs ih=>
    let next:=saveVotes B (f x) x
    have h:=ih next alive
    have plive:=earlier_live next f xs j alive
    change y∈((advance next f xs)[j.val]).rows ↔ _
    rw [h,List.mem_cons]
    by_cases yes : (f x)[j.val]
    · have new : next[j.val]=B[j.val].offer x:=by simp [next,saveVotes,yes]
      rw [new] at plive ⊢
      rw [row_offer _ _ _ plive]
      by_cases eq : y=x <;> simp_all
    · have new : next[j.val]=B[j.val]:=by simp [next,saveVotes,yes]
      rw [new]
      by_cases eq : y=x <;> simp_all

def fixedReference (c : CopyCode n k cap b) (D cut : ℕ) (s : Frame n k cap b)
    (id : Edge n ↪ Fin m) (t : Fin m → EdgeTicket k D) (U : Finset (Record n)) :=
  edgeSet (tagged s.boxes (promisedVotes c s D id t) cut U)

theorem fixed_only_old (c : CopyCode n k cap b) (D cut : ℕ) (s : Frame n k cap b)
    (id : Edge n ↪ Fin m) (t u : Fin m → EdgeTicket k D) (U : Finset (Record n))
    (causal : readsEarlier (c.candidate s.colors)) (same : ∀e j,j.val<cut→t e j=u e j) :
    fixedReference c D cut s id t U=fixedReference c D cut s id u U := by
  unfold fixedReference tagged
  congr 2
  ext x
  simp only [mem_filter]
  exact and_congr_right (fun _=>by unfold promisedVotes;rw [before_agrees cut _ _ (older_tickets_preserved D cut
    (c.candidate s.colors) causal s.policies s.policies x (t (id x.edge)) (u (id x.edge))
      (fun _ _=>rfl) (same _))])

theorem live_reference_boxes (c : CopyCode n k cap b) (guard : Frame n k cap b→Bool) (D cut : ℕ) (id : Edge n ↪ Fin m) (t : Fin m → EdgeTicket k D)
    (s : Frame n k cap b) (h out : FullHistory n k cap b) (beg : h.current=some s)
    (causal : readsEarlier (c.candidate s.colors)) (ops : List (Op (Window k) (Record n)))
    (frozen : ∀op∈ops,preservesPrefix c cut op)
    (can : out∈(fixedOps (tracedOp c guard) (ticketArrival c guard D) t (ops.map (keyOp id)) h).support)
    (last : Frame n k cap b) (alive : out.current=some last) (liveBoxes : ∀j : Fin k,isStopped last.boxes[j.val]=false) :
    prefixGraph last.boxes cut=fixedReference c D cut s id t (offeredRows ops).toFinset := by
  let f:=promisedVotes c s D id t
  let xs:=offeredRows ops
  have prior : samePrefix cut s s.boxes h := by intro v eq;rw [beg] at eq;cases eq;exact ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩
  have reached:=unchanged_prefix_slots c _ D cut id t s causal ops frozen s.boxes h out prior can last alive
  have rows (j : Fin k) (hj : j.val<cut) (y : Record n) :
      y∈last.boxes[j.val].rows ↔ y∈s.boxes[j.val].rows ∨ y∈xs ∧ (f y)[j.val] := by
    have eq : last.boxes[j.val]=(advance s.boxes f xs)[j.val] := (reached.2 j hj).2
    have good : isStopped last.boxes[j.val]=false:=liveBoxes j
    rw [eq] at good ⊢
    exact live_advanced_row s.boxes f xs j good y
  have iffRow (box : Vector (Box (Record n) cap) k) (y : Record n) :
      y∈(maskRows box (fun mask _=>beforeHit cut mask)).toFinset ↔ ∃j : Fin k,j.val<cut ∧ y∈box[j.val].rows := by
    simp only [List.mem_toFinset,maskRows,List.mem_filter,before_iff,knownTags,Vector.getElem_ofFn,decide_eq_true_eq]
    exact ⟨And.right,fun ⟨j,hj,hit⟩=>⟨(sourceRows_iff _ _).mpr ⟨j,hit⟩,j,hj,hit⟩⟩
  unfold prefixGraph fixedReference tagged
  congr 1;ext y
  simp only [iffRow,mem_union,mem_filter,List.mem_toFinset,before_iff]
  constructor
  · rintro ⟨j,jc,hj⟩
    rcases (rows j jc y).mp hj with old | ⟨yes,hit⟩
    · exact Or.inl ⟨j,jc,old⟩
    · exact Or.inr ⟨yes,j,jc,hit⟩
  · rintro (⟨j,jc,old⟩|⟨yes,j,jc,hit⟩)
    · exact ⟨j,jc,(rows j jc y).mpr (Or.inl old)⟩
    · exact ⟨j,jc,(rows j jc y).mpr (Or.inr ⟨yes,hit⟩)⟩

theorem live_reference (c : CopyCode n k cap b) (width D cut : ℕ) (id : Edge n ↪ Fin m) (t : Fin m → EdgeTicket k D)
    (s : Frame n k cap b) (h out : FullHistory n k cap b) (beg : h.current=some s)
    (causal : readsEarlier (c.candidate s.colors)) (ops : List (Op (Window k) (Record n)))
    (frozen : ∀op∈ops,preservesPrefix c cut op)
    (can : out∈(fixedOps (tracedOp c (frameGuard width)) (ticketArrival c (frameGuard width) D) t (ops.map (keyOp id)) h).support)
    (last : Frame n k cap b) (alive : out.current=some last) (allowed : frameGuard width last=true) :
    prefixGraph last.boxes cut=fixedReference c D cut s id t (offeredRows ops).toFinset := by
  exact live_reference_boxes c (frameGuard width) D cut id t s h out beg causal ops frozen can last alive (fun j=>((of_decide_eq_true allowed) j).2.2.2)

end MatchingPTAS.CausalCall
