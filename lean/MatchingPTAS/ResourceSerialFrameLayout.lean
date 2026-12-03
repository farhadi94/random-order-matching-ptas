import MatchingPTAS.ResourceSerialSlotLayout
import MatchingPTAS.ResourceSerialReachedWrite
import MatchingPTAS.ResourceSerialRateSpace

/-! Space for reached physical frames and temporary original rows. Each
word count is multiplied by its actual width. -/
namespace MatchingPTAS.Resources.Serial
variable {n k cap b w B u v D A U S : ℕ}

abbrev PolicyWords (n u : ℕ) := Option (Fin (2^u)×StampArray n u)
abbrev FrameWords (n k cap b w B u : ℕ) := Vector (Vertices n) b × Vector (Vertices n) k ×
    Vector (TightBox n cap B) k × Vector (PolicyWords n u) k × Vector (SlotWords n cap w u B) k

def policyFrom : PolicyWords n u→Option (Departure n)
  | none=>none
  | some (z,ts)=>some ⟨z.val,ts.map Fin.val⟩

def policyWords (p : Option (Departure n)) (fit : GridPol S p) (size : S<2^u) : PolicyWords n u:=
  match p with
  | none=>none
  | some z=>some (⟨z.stages,fit.1.trans_lt size⟩,stampWords z.stamp (fun j=>(fit.2 j).trans_lt size))

theorem policy_roundtrip (p : Option (Departure n)) (fit : GridPol S p) (size : S<2^u) :
    policyFrom (policyWords p fit size)=p:=by cases p with
  | none=>rfl
  | some z=>simp [policyFrom,policyWords,stamp_words]

def frameWords (s : StoredFrame n k cap b w) (source : AllRows (recordBound B) (s.denote D))
    (grid : GridFrame D A U S (s.denote D)) (size : S<2^u) : FrameWords n k cap b w B u :=
  let slotFit (j : Fin k) : stampOk s.slots[j.val] u :=by
    have g : GridSlot D A U S (s.slots[j.val].denote D):=by simpa only [StoredFrame.denote,Vector.getElem_map] using (grid j).1
    cases e:s.slots[j.val] with
    | reference | frozen=>rw [e] at g;exact fun i=>(g.2 i).trans_lt size
    | candidates | degrees=>rw [e] at g;exact fun i=>(g.1.2 i).trans_lt size
    | stopped=>trivial
  let labels (j : Fin k) : slotLabels B s.slots[j.val] :=by
    have h:=(source j).2
    simp only [StoredFrame.denote,Vector.getElem_map] at h
    cases e:s.slots[j.val] with
    | reference=>rw [e] at h;exact h
    | candidates | degrees | frozen | stopped=>trivial
  (s.colors,s.censors,Vector.ofFn (fun j=>⟨s.boxes[j.val],(source j).1⟩),
    Vector.ofFn (fun j=>policyWords s.policies[j.val] (grid j).2 size),
    Vector.ofFn (fun j=>asWords s.slots[j.val] (slotFit j) (labels j)))

def frameFrom : FrameWords n k cap b w B u→StoredFrame n k cap b w
  | (col,censor,box,policies,slots)=>⟨col,censor,box.map Subtype.val,policies.map policyFrom,slots.map slotFrom⟩

theorem frame_roundtrip (s : StoredFrame n k cap b w) (source : AllRows (recordBound B) (s.denote D))
    (grid : GridFrame D A U S (s.denote D)) (size : S<2^u) :
    frameFrom (frameWords s source grid size)=s:=by
  cases s with | mk colors censors boxes policies slots=>
    simp only [frameWords,frameFrom,StoredFrame.mk.injEq,true_and]
    refine ⟨?_,?_,?_⟩ <;> apply Vector.ext <;> intro i hi <;> simp [slot_roundtrip] <;> exact policy_roundtrip _ _ _

def frameShape (n k cap b B v w u : ℕ) :=
  (((1+v)*n)*b)+((((1+v)*n)*k)+((1+(v+v+(B+B)+1)*cap)*k+
    ((1+(u+u*n))*k+slotCapacity n cap B v w u*k)))

def frameField (labels : n≤2^v) (k cap b B w u : ℕ) : FieldCode (FrameWords n k cap b w B u) (frameShape n k cap b B v w u) :=
  ((endpointField labels).vector b).pair (((endpointField labels).vector k).pair (((boxField (cap:=cap) (B:=B) labels).vector k).pair
    ((((naturalField u).pair ((naturalField u).vector n)).opt.vector k).pair ((slotField labels cap B w u).vector k))))

theorem live_frame_bits (labels : n≤2^v) (size : S<2^u) :
    Nonempty ({s : StoredFrame n k cap b w // AllRows (recordBound B) (s.denote D) ∧ GridFrame D A U S (s.denote D)}
      ↪ Fin (2^frameShape n k cap b B v w u)) :=
  ⟨⟨fun s=>(frameField labels k cap b B w u).put (frameWords s.val s.property.1 s.property.2 size),by
    intro x y h
    have raw:=(frameField labels k cap b B w u).faithful h
    exact Subtype.ext ((frame_roundtrip x.val _ _ size).symm.trans ((congrArg frameFrom raw).trans (frame_roundtrip y.val _ _ size)))⟩⟩

/-- Up to six working row lists cover materializing the bank, stable
deduplication, selection, the censor filter, coin replay and reversal.
Each is bounded by the total bank capacity. -/
theorem temporary_label_bits (labels : n≤2^v) :
    Nonempty ((Fin 6→{xs : List (SmallRecord n B) // xs.length≤k*cap}) ↪
      Fin (2^(((1+(v+v+(B+B)))*(k*cap))*6))) :=
  let c:=((recordField (B:=B) labels).list (k*cap)).fixed 6
  ⟨⟨c.put,c.faithful⟩⟩

end MatchingPTAS.Resources.Serial
