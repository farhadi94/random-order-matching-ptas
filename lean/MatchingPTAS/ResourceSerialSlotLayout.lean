import MatchingPTAS.ResourceSerialFieldSpace
import MatchingPTAS.ResourceSerialBoundary

/-! A fixed panel for a physical slot. Decoding recovers every sign bit,
including signed zero, and the precise order of every stored record. -/
namespace MatchingPTAS.Resources.Serial
variable {n cap w B u v q : ℕ} {X : Type}

def FieldCode.vector (c : FieldCode X q) (n : ℕ) : FieldCode (Vector X n) (q*n) :=
  (c.fixed n).pull (fun v j=>v[j.val]) (by intro x y h;apply Vector.ext;intro j hj;exact congrFun h ⟨j,hj⟩)

def naturalField (u : ℕ) : FieldCode (Fin (2^u)) u:=⟨id,Function.injective_id⟩

abbrev SignArray (n w : ℕ) := Vector (Bool×Word w) n
abbrev StampArray (n u : ℕ) := Vector (Fin (2^u)) n
abbrev SnapWords (n w u : ℕ) := SignArray n w × StampArray n u × Vector Bool n
abbrev TightBox (n cap B : ℕ) := {bx : Box (Record n) cap // ∀x∈bx.rows,recordBound B x}
abbrev SlotWords (n cap w u B : ℕ) := Fin (2^3) × SnapWords n w u × TightBox n cap B × Vertices n × SignArray n w × SignArray n w

def signField (n w : ℕ) := (oneBit.pair (rawWord w)).vector n
def snapField (n w u : ℕ) := (signField n w).pair (((naturalField u).vector n).pair (oneBit.vector n))
def slotField (labels : n≤2^v) (cap B w u : ℕ) :=
  (naturalField 3).pair ((snapField n w u).pair ((boxField (cap:=cap) (B:=B) labels).pair
    ((endpointField labels).pair ((signField n w).pair (signField n w)))))

def stampWords (x : Vector ℕ n) (fit : ∀j : Fin n,x[j.val]<2^u) : StampArray n u :=
  Vector.ofFn (fun j=>⟨x[j.val],fit j⟩)
theorem stamp_words (x : Vector ℕ n) (fit : ∀j : Fin n,x[j.val]<2^u) :
    (stampWords x fit).map Fin.val=x:=by apply Vector.ext;intro;simp [stampWords]

def snapshot (p : StoredSnap n w) (fit : ∀j : Fin n,p.stamp[j.val]<2^u) : SnapWords n w u :=
  (p.loads,stampWords p.stamp fit,p.byLoad)

def snapFrom (p : SnapWords n w u) : StoredSnap n w:=⟨p.1,p.2.1.map Fin.val,p.2.2⟩
theorem snapshot_correct (p : StoredSnap n w) (fit : ∀j : Fin n,p.stamp[j.val]<2^u) :
    snapFrom (snapshot p fit)=p:=by simp [snapFrom,snapshot,stamp_words]

def slotLabels (B : ℕ) : StoredSlot n cap w→Prop
  | .reference _ bx=>∀x∈bx.rows,recordBound B x
  | _=>True

def asWords (s : StoredSlot n cap w) (fit : stampOk s u) (saved : slotLabels B s) : SlotWords n cap w u B :=
  let blank:=Vector.replicate n (false,zero w)
  let empty : TightBox n cap B:=⟨.stopped,by simp [Box.rows]⟩
  let none : Vertices n:=⟨[],by simp⟩
  match s with
  | .reference p bx=>(0,snapshot p fit,⟨bx,saved⟩,none,blank,blank)
  | .candidates p T x y=>(1,snapshot p fit,empty,T,x,y)
  | .degrees p T x y=>(2,snapshot p fit,empty,T,x,y)
  | .frozen p=>(3,snapshot p fit,empty,none,blank,blank)
  | .stopped=>(4,(blank,Vector.replicate n 0,Vector.replicate n false),empty,none,blank,blank)

def slotFrom : SlotWords n cap w u B→StoredSlot n cap w
  | (tag,p,records,T,x,y)=>
    match tag.val with
    | 0=>.reference (snapFrom p) records.val
    | 1=>.candidates (snapFrom p) T x y
    | 2=>.degrees (snapFrom p) T x y
    | 3=>.frozen (snapFrom p)
    | _=>.stopped

theorem slot_roundtrip (s : StoredSlot n cap w) (fit : stampOk s u) (saved : slotLabels B s) :
    slotFrom (asWords s fit saved)=s:=by cases s <;> simp [slotFrom,asWords] <;> exact snapshot_correct _ _

def slotCapacity (n cap B v w u : ℕ) :=
  3+(((1+w)*n+(u*n+1*n))+((1+(v+v+(B+B)+1)*cap)+((1+v)*n+((1+w)*n+(1+w)*n))))

theorem slot_bits (labels : n≤2^v) :
    Nonempty ({s : StoredSlot n cap w // stampOk s u ∧ slotLabels B s} ↪ Fin (2^slotCapacity n cap B v w u)) :=
  ⟨⟨fun s=>(slotField labels cap B w u).put (asWords s.val s.property.1 s.property.2),by
    intro x y h
    have raw:=(slotField labels cap B w u).faithful h
    exact Subtype.ext ((slot_roundtrip x.val _ _).symm.trans ((congrArg slotFrom raw).trans (slot_roundtrip y.val _ _)))⟩⟩

end MatchingPTAS.Resources.Serial
