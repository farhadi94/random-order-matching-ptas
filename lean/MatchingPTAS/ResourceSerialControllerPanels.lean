import MatchingPTAS.ResourceSerialAdminSpace

/-! Simultaneous encoding of the old and new reached register banks,
working replay lists, and the table memory actually used by the frozen votes. -/
namespace MatchingPTAS.Resources.Serial
variable {n k cap b w B u v D A U S o : ℕ}

def romFields (o : ℕ) : (r : ℕ)→FieldCode (ROM o r) ((2^r)*o)
  | 0=>by
    rw [pow_zero,one_mul]
    exact (rawWord o).pull (fun x=>match x with | .leaf y=>y) (by intro x y e;cases x;cases y;congr)
  | r+1=>by
    have width : ((2^r)*o)+((2^r)*o)=(2^(r+1))*o:=by rw [pow_succ];ring
    rw [←width]
    exact ((romFields o r).pair (romFields o r)).pull
      (fun x=>match x with | .fork l h=>(l,h)) (by intro x y e;cases x;cases y;simp at e;rcases e with ⟨rfl,rfl⟩;rfl)

abbrev ReachedFrame (n k cap b w B D A U S : ℕ) :=
  {s : StoredFrame n k cap b w // AllRows (recordBound B) (s.denote D) ∧ GridFrame D A U S (s.denote D)}

def reachedField (ids : n≤2^v) (size : S<2^u) :
    FieldCode (ReachedFrame n k cap b w B D A U S) (frameShape n k cap b B v w u) :=
  (frameField ids k cap b B w u).pull (fun s=>frameWords s.val s.property.1 s.property.2 size) (by
    intro x y h
    exact Subtype.ext ((frame_roundtrip x.val _ _ size).symm.trans ((congrArg frameFrom h).trans (frame_roundtrip y.val _ _ size))))

def totalPanelBits (n k cap b B v w u o addr : ℕ) :=
  (frameShape n k cap b B v w u+frameShape n k cap b B v w u)+
    (((1+(v+v+(B+B)))*(k*cap))*6+((2^((addr+addr)+addr)*o+2^((addr+addr)+addr)*o)*k))

theorem panel_encoder (ids : n≤2^v) (size : S<2^u) (addr : ℕ) :
    Nonempty (((ReachedFrame n k cap b w B D A U S × ReachedFrame n k cap b w B D A U S) ×
      (Fin 6→{xs : List (SmallRecord n B)//xs.length≤k*cap}) ×
      (Fin k → ROM o ((addr+addr)+addr) × ROM o ((addr+addr)+addr))) ↪
      Fin (2^totalPanelBits n k cap b B v w u o addr)) :=
  let frame:=reachedField (n:=n) (k:=k) (cap:=cap) (b:=b) (w:=w) (B:=B) (D:=D) (A:=A) (U:=U) ids size
  let records:=((recordField (B:=B) ids).list (k*cap)).fixed 6
  let r:=romFields o ((addr+addr)+addr)
  let packed:=(frame.pair frame).pair (records.pair ((r.pair r).fixed k))
  ⟨⟨packed.put,packed.faithful⟩⟩

theorem panel_charged (n k cap b B v w u S o : ℕ) :
    totalPanelBits n k cap b B v w u o (wordBits (S+1)) ≤ adminSpace n k cap b v B w u S o :=by
  let addr:=wordBits (S+1)
  unfold totalPanelBits adminSpace transientPanel peakRateWords
  dsimp only
  ring_nf
  omega

end MatchingPTAS.Resources.Serial
